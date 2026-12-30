import MLEJets.NlBetaQuLikThm
import MLEJets.NlBetaQuNuis51o
import MLEJets.Bridge.P2CNuisStabGen_51p
import MLEJets.Bridge.NlBetaNoisyStar_52m
import MLEJets.Bridge.P2NoisyEta
import MLEJets.Bridge.LamMinimax
import MLEJets.Bridge.Convolution_56b
import MLEJets.Bridge.NlBetaExtend51r
import MLEJets.Bridge.ConvSubGen_56n
import MLEJets.Bridge.P1OneStepMeas
import MLEJets.Bridge.P1OneStepL2
import MLEJets.Bridge.P1CorVerifyDQumleConcrete

/-!
# `thm:main1`(c), one-step part: efficiency on any design, smoothness unknown, no measurement error

Paper: sections/part1.tex l.29-30 ("the conclusions of (b) for the one-step estimator hold under the same conditions"),
supp/part1.tex l.169-216 (`pa-lem:verify`, smoothness unknown). Any design of distinct points in a bounded set.

* `NlBetaLocal.thm_main1c_paper_56p`: the paper-level statement (family on `Theta' x H'`, `ass:score`(a), `ass:info`).
* `NlBetaFamily.main1c_56p`: the same for a globally defined family; `Main1c_56p`: the conclusions.
* `Witness.main1c_witness_56p`: every hypothesis of `main1c_56p` holds on an example.

`tail_gD_le_56p`, `nlbetaN_hF2_56p`, `nlbetaN_hF4_56p`, `nlbetaN_V3_56p`, `rates_56p`, `norming_56p` are the proofs of
`tail_gD_le`, `nlbetaN_hF2`, `nlbetaN_hF4`, `nlbetaN_V3`, `rates_paper`, `nlbetaN_norming` with weaker hypotheses: a
density bound `Kp n` in place of the quasi-uniform separation, the moment of `mu_T` in place of the Christoffel density,
and `ass:info` in place of `prop:quorders`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

theorem tail_gD_le_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Ck : ℝ} (hCk0 : 0 ≤ Ck) {Kp : ℕ → ℝ} (hKp0 : ∀ n, 0 ≤ Kp n)
    (hgDK : ∀ n ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp n)) {pbar : ℝ} (hpbar : 0 ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (Wh : (P.p1CovC L Kd x Δ).Whitening) (n : ℕ),
      ∀ A : ℝ, 1 ≤ A → ∀ (g : E → ℝ) (Cg p : ℝ), 0 ≤ Cg → p ≤ pbar → Measurable g → (∀ ω, 0 ≤ g ω) →
      (∀ ω : E, A < ‖ω‖ → g ω ≤ Cg * (1 + ‖ω‖) ^ p) →
      IntegrableOn (fun ω => g ω * (P.p1CovC L Kd x Δ).gD n ω) (closedBall (0 : E) A)ᶜ ∧
      ∫ ω in (closedBall (0 : E) A)ᶜ, g ω * (P.p1CovC L Kd x Δ).gD n ω ≤
        Cg * (Ct * (Kp n * A ^ ((d : ℝ) - (2 * P.β0 - pbar)))) := by
  have hd1 : 1 ≤ d := hd
  have hβd : (d : ℝ) ≤ 2 * P.β0 := P.dim_lt.le
  set s := 2 * P.β0 - pbar with hsdef
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsd : 0 < s - d := by linarith
  have hC0 : 0 < P.C0 := P.C0_pos
  set Ct := Ck * P.C0 * (d * V * (1 / (s - d)))
  refine ⟨Ct, by positivity, fun Wh n A hA g Cg p hCg hp hgm hg0 hgb => ?_⟩
  have hA0 : 0 < A := by linarith
  have hKp : 0 ≤ Kp n := hKp0 n
  have hgD := hgDK n
  have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  set S : Set E := (closedBall (0 : E) A)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hmem : ∀ ω : E, ω ∈ S ↔ A < ‖ω‖ := fun ω => by simp [S]
  set G : E → ℝ := fun ω => g ω * (P.p1CovC L Kd x Δ).gD n ω
  have hGm : Measurable G := hgm.mul (P1CovData.measurable_gD _ n)
  have hGb : ∀ ω : E, A < ‖ω‖ → S.indicator G ω ≤ (Cg * Ck * Kp n * P.C0) * ‖ω‖ ^ (-s) := by
    intro ω hω
    rw [indicator_of_mem ((hmem ω).2 hω)]
    have h1 : 1 ≤ ‖ω‖ := hA.trans hω.le
    have hpow : (1 + ‖ω‖) ^ p * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ ‖ω‖ ^ (-s) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg ω])]
      have he : p + -(2 * P.β0) ≤ -s := by simp only [s]; linarith
      have he0 : p + -(2 * P.β0) ≤ 0 := he.trans (by linarith)
      calc (1 + ‖ω‖) ^ (p + -(2 * P.β0)) ≤ ‖ω‖ ^ (p + -(2 * P.β0)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he0
        _ ≤ ‖ω‖ ^ (-s) := Real.rpow_le_rpow_of_exponent_le h1 he
    calc G ω ≤ (Cg * (1 + ‖ω‖) ^ p) * (P.f0 ω * (Ck * Kp n)) :=
          mul_le_mul (hgb ω hω) (hgD ω) (hgD0 ω) (by positivity)
      _ ≤ (Cg * (1 + ‖ω‖) ^ p) * ((P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * (Ck * Kp n)) := by
          gcongr; exact P.hi ω
      _ = (Cg * Ck * Kp n * P.C0) * ((1 + ‖ω‖) ^ p * (1 + ‖ω‖) ^ (-(2 * P.β0))) := by ring
      _ ≤ _ := by gcongr
  have h := tail_int hd1 (s := s) (by linarith) hA0 (Cst := Cg * Ck * Kp n * P.C0) (by positivity)
    (h := S.indicator G) (hGm.indicator hS).aestronglyMeasurable
    (fun ω => by by_cases hω : ω ∈ S <;> simp [hω, G, mul_nonneg (hg0 ω) (hgD0 ω)])
    (fun ω hω => by rw [indicator_of_notMem (by rw [hmem]; exact not_lt.2 hω)]) hGb
  refine ⟨(integrable_indicator_iff hS).1 h.1, ?_⟩
  rw [← integral_indicator hS]
  refine h.2.trans (le_of_eq ?_)
  simp only [Ct, V]
  field_simp

set_option maxHeartbeats 1600000 in
theorem nlbetaN_hF2_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH)
    {Ck : ℝ} (hCk0 : 0 ≤ Ck) {Kp : ℕ → ℝ} (hKp : ∀ n, 0 ≤ Kp n)
    (hgD : ∀ n ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp n))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - (2 * bbar + δ))
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => Kp n *
      Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ)))) atTop (𝓝 0))
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    HF2 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) D2rE Me (P.calU L Δ Θc b) H kl₁ kl₂) H := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le_56p hd L Kd x Δ hCk0 hKp hgD (by positivity : (0:ℝ) ≤ 2 * bbar + δ) hs
  have hCF := hN.CF_nonneg
  set B0 := Real.exp ((1 + CF) * R + BH)
  set Cb := max CF 2
  have hCb0 : 0 ≤ Cb := le_trans (by norm_num) (le_max_right CF 2)
  have hB0 : 0 ≤ B0 := (Real.exp_pos _).le
  have hBb : 0 ≤ Bb := by
    obtain ⟨n, hn1, hn2⟩ := (hbA.and hA1).exists
    exact (mul_nonneg (hb0 n) (Real.log_nonneg (by linarith))).trans hn1
  refine hF2_tr Wh (P.DrC L Δ) D2rE Me _ _ kl₁ kl₂ (Atr := Atr) (P.DrC_meas_at L Δ)
    (P.DrC_abs_gD_int L Kd x Δ) ?_ ?_
  · -- the band
    intro T ε hε
    set K1 := B0 * Real.exp (2 * Bb) * Cb + 1
    have hK1 : 0 < K1 := by positivity
    have hev : ∀ᶠ n in atTop, ∀ a, |Δ n a| * P.mband L Atr n a ≤ ε / K1 := by
      rw [eventually_all]; intro a
      exact (P.Δ_mband_tendsto L Δ Atr hΔ hΔβ a).eventually (ge_mem_nhds (div_pos hε hK1))
    filter_upwards [hball T, hbA, hev] with n hbn hbAn hevn u hu η hη a ω hω
    have huU := hbn (by simpa using hu)
    have h1 := P.dr_calU L Kd x Δ hN b huU hη ω a
    have hgrow : (1 + ‖ω‖) ^ (2 * b n) ≤ Real.exp (2 * Bb) := by
      rw [Real.rpow_def_of_pos (by linarith [norm_nonneg ω])]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [norm_nonneg ω])
        (by linarith : 1 + ‖ω‖ ≤ 1 + Atr n)) (hb0 n)
      nlinarith
    have hm0 := P.menvC_nonneg w hN.w0 L n a ω
    have hmb : P.menvC w L n a ω ≤ P.mband L Atr n a := (P.menvC_le w hN.w0 hN.w1 L n a ω).2 (Atr n) hω
    have hmb0 : 0 ≤ P.mband L Atr n a := hm0.trans hmb
    calc |P.DrC L Δ n u η ω (Pi.single a 1)|
        ≤ B0 * Cb * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n) := h1
      _ ≤ B0 * Cb * (|Δ n a| * P.mband L Atr n a) * Real.exp (2 * Bb) := by
          gcongr
      _ ≤ B0 * Cb * (ε / K1) * Real.exp (2 * Bb) := by gcongr; exact hevn a
      _ = (B0 * Real.exp (2 * Bb) * Cb) * (ε / K1) := by ring
      _ ≤ K1 * (ε / K1) := by gcongr; simp only [K1]; linarith
      _ = ε := by field_simp
  · -- the tail
    intro T ε hε
    set c1 := B0 * Cb * (1 + δ⁻¹)
    have hc1 : 0 ≤ c1 := by positivity
    have hlim : ∀ a, Tendsto (fun n => (c1 * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))) *
        (Ct * (Kp n * Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ))))))
        atTop (𝓝 0) := fun a => by
      simpa using ((P.Δ_cβ_tendsto L Δ Atr hA1 hΔ hΔβ a).const_mul c1).mul (hrate.const_mul Ct)
    have hev : ∀ᶠ n in atTop, ∀ a, (c1 * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))) *
        (Ct * (Kp n * Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ))))) ≤ ε := by
      rw [eventually_all]; intro a; exact (hlim a).eventually (ge_mem_nhds hε)
    filter_upwards [hball T, hbn, hA1, hev] with n hbn' hbnb hA hevn u hu η hη a
    have huU := hbn' (by simpa using hu)
    have hcβ0 : 0 ≤ |Δ n a| * (if a = P.iβ then 1 + |L n| else 1) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have ht := htail Wh n (Atr n) hA
      (fun ω => |P.DrC L Δ n u η ω (Pi.single a 1)|) (c1 * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1)))
      (2 * b n + δ) (mul_nonneg hc1 hcβ0) (by linarith) (P.DrC_meas_at L Δ n a u η).abs (fun _ => abs_nonneg _)
      (fun ω hω => by
        have h1 := P.dr_calU L Kd x Δ hN b huU hη ω a
        have hm := (P.menvC_le w hN.w0 hN.w1 L n a ω).1
        have hlog := one_add_log_le δ hδ ‖ω‖ (norm_nonneg ω)
        have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
        have hcβ : 0 ≤ (if a = P.iβ then 1 + |L n| else 1 : ℝ) := by split_ifs <;> positivity
        have hp : (1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ δ = (1 + ‖ω‖) ^ (2 * b n + δ) :=
          (Real.rpow_add hpos _ _).symm
        have he : 0 ≤ (1 + ‖ω‖) ^ (2 * b n) := by positivity
        calc |P.DrC L Δ n u η ω (Pi.single a 1)|
            ≤ B0 * Cb * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n) := h1
          _ ≤ B0 * Cb * (|Δ n a| * ((if a = P.iβ then 1 + |L n| else 1) *
                ((1 + δ⁻¹) * (1 + ‖ω‖) ^ δ))) * (1 + ‖ω‖) ^ (2 * b n) := by
              gcongr
              exact hm.trans (mul_le_mul_of_nonneg_left hlog hcβ)
          _ = c1 * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1)) *
                ((1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ δ) := by simp only [c1]; ring
          _ = _ := by rw [hp])
    exact ht.2.trans (by simpa [mul_assoc] using hevn a)

set_option maxHeartbeats 1600000 in
theorem nlbetaN_hF4_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {w : Fin q → E → ℝ} (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1)
    (hwm : ∀ j, Measurable (w j))
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {Cs : ℝ} (hCs : 0 ≤ Cs)
    {Ck : ℝ} (hCk0 : 0 ≤ Ck) {Kp : ℕ → ℝ} (hKp : ∀ n, 0 ≤ Kp n)
    (hgD : ∀ n ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp n))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - 4 * (2 * bbar + δ))
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA : Tendsto Atr atTop atTop) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => Kp n *
      Atr n ^ ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbar + δ)))) atTop (𝓝 0))
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hEig : EigBdd Γ)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 2)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal C')
    (hL4 : ∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    HF4 ((P.p1CovC L Kd x Δ).toRepTr Wh DrE D2rE (P.MeC w L Δ b Cs) (P.calU L Δ Θc b) H kl₁ kl₂) Γ := by
  classical
  have hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n := hA.eventually_ge_atTop 1
  have hBb : 0 ≤ Bb := by
    obtain ⟨n, hn1, hn2⟩ := (hbA.and hA1).exists
    exact (mul_nonneg (hb0 n) (Real.log_nonneg (by linarith))).trans hn1
  set pbar := 4 * (2 * bbar + δ)
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le_56p hd L Kd x Δ hCk0 hKp hgD (by positivity : (0:ℝ) ≤ pbar) hs
  set G : ℕ → Fin q → ℝ := fun n a => Cs * (1 + δ⁻¹) * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))
  have hG0 : ∀ n a, 0 ≤ G n a := fun n a => by
    have : 0 ≤ (if a = P.iβ then 1 + |L n| else 1 : ℝ) := by split_ifs <;> positivity
    positivity
  have hGt : ∀ a, Tendsto (fun n => G n a) atTop (𝓝 0) := fun a => by
    simpa [G] using (P.Δ_cβ_tendsto L Δ Atr hA1 hΔ hΔβ a).const_mul (Cs * (1 + δ⁻¹))
  set rate := fun n => Ct * (Kp n * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar)))
  have hrt : Tendsto rate atTop (𝓝 0) := by simpa [rate] using hrate.const_mul Ct
  -- the tail of `M^k`, `1 ≤ k ≤ 4`
  have htk : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω in (closedBall (0 : E) (Atr n))ᶜ, ENNReal.ofReal (P.MeC w L Δ b Cs n a ω ^ k)
        ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal (G n a ^ k * rate n) := by
    intro k hk1 hk4
    filter_upwards [hbn, hA1] with n hbn' hA' a
    have hMm : Measurable fun ω : E => P.MeC w L Δ b Cs n a ω ^ k :=
      (P.measurable_MeC w hwm L Δ b Cs n a).pow_const k
    have hp : (k : ℝ) * (2 * b n + δ) ≤ pbar := by
      have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
      have h0 : 0 ≤ 2 * b n + δ := by linarith [hb0 n]
      have h1 : 2 * b n + δ ≤ 2 * bbar + δ := by linarith
      calc (k : ℝ) * (2 * b n + δ) ≤ 4 * (2 * b n + δ) := mul_le_mul_of_nonneg_right hk' h0
        _ ≤ pbar := by simp only [pbar]; linarith
    have ht := htail Wh n (Atr n) hA' (fun ω => P.MeC w L Δ b Cs n a ω ^ k)
      (G n a ^ k) ((k : ℝ) * (2 * b n + δ)) (pow_nonneg (hG0 n a) k) hp hMm
      (fun ω => pow_nonneg (P.MeC_le w hw0 hw1 L Δ b hCs hδ n a ω).1 k) (fun ω hω => by
        obtain ⟨h0, h1⟩ := P.MeC_le w hw0 hw1 L Δ b hCs hδ n a ω
        have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
        calc P.MeC w L Δ b Cs n a ω ^ k ≤ (G n a * (1 + ‖ω‖) ^ (2 * b n + δ)) ^ k := pow_le_pow_left₀ h0 h1 k
          _ = G n a ^ k * (1 + ‖ω‖) ^ ((k : ℝ) * (2 * b n + δ)) := by
              rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (2 * b n + δ)), ← Real.rpow_mul hpos.le]
              ring_nf)
    rw [P.lintegral_μT_eq L Kd x Δ Wh n (fun ω => pow_nonneg (P.MeC_le w hw0 hw1 L Δ b hCs hδ n a ω).1 k) hMm
      measurableSet_closedBall.compl ht.1]
    exact ENNReal.ofReal_le_ofReal (ht.2.trans (le_of_eq (by simp only [rate]; try ring)))
  have hEb : ∀ᶠ n in atTop, ∀ _a : Fin q, ∀ ω : E, ‖ω‖ ≤ Atr n → (1 + ‖ω‖) ^ (2 * b n) ≤ Real.exp (2 * Bb) := by
    filter_upwards [hbA] with n hbAn a ω hω
    rw [Real.rpow_def_of_pos (by linarith [norm_nonneg ω])]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [norm_nonneg ω])
      (by linarith : 1 + ‖ω‖ ≤ 1 + Atr n)) (hb0 n)
    nlinarith
  refine hF4_tr_prod Wh DrE D2rE _ _ _ kl₁ kl₂ hEig hA (Δm := fun n a ω => |Δ n a| * P.menvC w L n a ω)
    (e := fun n a ω => (1 + ‖ω‖) ^ (2 * b n)) hCs (Real.exp_pos _).le (fun n a ω => rfl)
    (fun n a ω => mul_nonneg (abs_nonneg _) (P.menvC_nonneg w hw0 L n a ω)) (fun n a ω => by positivity) hEb
    hL2 hL4 ?_ ?_ ?_
  · intro a ε hε
    filter_upwards [(P.Δ_mband_tendsto L Δ Atr hΔ hΔβ a).eventually (ge_mem_nhds hε)] with n hn ω hω
    exact (mul_le_mul_of_nonneg_left ((P.menvC_le w hw0 hw1 L n a ω).2 (Atr n) hω) (abs_nonneg _)).trans hn
  · -- `∫_{tail} M² ≤ C`
    have hb : ∀ a, ∀ᶠ n in atTop, G n a ^ 2 * rate n ≤ 1 := fun a => by
      have : Tendsto (fun n => G n a ^ 2 * rate n) atTop (𝓝 0) := by simpa using ((hGt a).pow 2).mul hrt
      exact this.eventually (ge_mem_nhds one_pos)
    refine ⟨1, ?_⟩
    have hb' : ∀ᶠ n in atTop, ∀ a, G n a ^ 2 * rate n ≤ 1 := by rw [eventually_all]; exact hb
    filter_upwards [htk 2 (by norm_num) (by norm_num), hb'] with n h1 h2 a
    exact (h1 a).trans (ENNReal.ofReal_le_ofReal (h2 a))
  · intro a
    have : Tendsto (fun n => ENNReal.ofReal (G n a ^ 4 * rate n)) atTop (𝓝 0) := by
      have h := ((hGt a).pow 4).mul hrt
      rw [show (0:ℝ) ^ 4 * 0 = 0 by norm_num] at h
      simpa using ENNReal.tendsto_ofReal h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [htk 4 (by norm_num) (by norm_num)] with n h1
    exact h1 a

set_option maxHeartbeats 1600000 in
theorem nlbetaN_V3_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n) {Dset : Set E} (hDb : Bornology.IsBounded Dset)
    (hxD : ∀ n j, x n j ∈ Dset) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) {BL : ℝ}
    (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    (hiii : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * P.menvβ Kd γ n a ≤ C)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hmom : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n ≤
        ENNReal.ofReal (Cm * Kd n)) :
    (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC (fun j => wP (γ j)) L n a ω) ^ 2)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal C') ∧
    (∀ a, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC (fun j => wP (γ j)) L n a ω) ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n) atTop (𝓝 0)) := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set w : Fin q → E → ℝ := fun j => wP (γ j)
  set C := P.p1CovC L Kd x Δ
  obtain ⟨Ci, hCi⟩ := hiii
  obtain ⟨Cm, hCm⟩ := hmom
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  -- `K V₁ ≤ menvβ_β`
  have hmβ : ∀ n, 1 ≤ Kd n → (Kd n : ℝ) * V1 ≤ P.menvβ Kd γ n P.iβ := fun n hn => by
    rw [← integral_ball_one hd]
    unfold menvβ mfun
    simp only [ite_eq_right P.τβ.symm, ite_true]
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
    · exact ((Wendland.continuous_mBeta (d := d) (by exact_mod_cast hn : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
  have hΔβK : ∀ᶠ n in atTop, Δ n P.iβ ^ 2 * Kd n ≤ Ci / V1 := by
    filter_upwards [hCi] with n hn
    rw [le_div_iff₀ hV1]
    have := mul_le_mul_of_nonneg_left (hmβ n (hK n)) (sq_nonneg (Δ n P.iβ))
    linarith [hn P.iβ]
  -- the power part via `lem:gdhs`(d): profiles `1` (for `τ`, `β`) and `w_{γ_j}`
  set ψ : Fin q → ℝ → ℝ := fun a => if a = P.iτ ∨ a = P.iβ then fun _ => 1 else psiP (γ a)
  set mp : Fin q → E → ℝ := fun a ω => ψ a ‖ω‖
  have hψ : ∀ a, Antitone (ψ a) := fun a => by
    simp only [ψ]; split_ifs
    · exact fun _ _ _ => le_rfl
    · exact psiP_antitone (hγ a)
  have hψm : ∀ a t, 0 ≤ ψ a t ∧ ψ a t ≤ 1 := fun a t => by
    simp only [ψ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact psiP_mem (hγ a) t
  -- `m^c_a = mp_a` for `a ≠ β`
  have hmc : ∀ n a ω, a ≠ P.iβ → P.menvC w L n a ω = mp a ω := fun n a ω ha => by
    simp only [menvC, mp, ψ, w]
    by_cases haτ : a = P.iτ
    · simp [haτ]
    · simp [haτ, ha, psiP_norm]
  -- `J_a ≤ menvβ_a`
  have hJ : ∀ n a, 1 ≤ Kd n → ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2 ≤ P.menvβ Kd γ n a := by
    intro n a hn
    by_cases hτβ : a = P.iτ ∨ a = P.iβ
    · have e : ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2 = (Kd n : ℝ) * V1 := by
        simp only [mp, ψ, ite_eq_left hτβ, one_pow]
        exact integral_ball_one hd
      rw [e]
      rcases hτβ with h | h
      · subst h
        unfold menvβ mfun
        simp only [ite_true, one_pow]
        exact (integral_ball_one hd).symm.le
      · subst h; exact hmβ n hn
    · push Not at hτβ
      unfold menvβ mfun
      simp only [ite_eq_right hτβ.1, ite_eq_right hτβ.2]
      refine le_of_eq (setIntegral_congr_fun measurableSet_ball fun ω _ => ?_)
      simp only [mp, ψ, ite_eq_right (not_or.2 hτβ), psiP_norm]
  obtain ⟨Cp, hCp⟩ := C.L2_of_gdhs hDb (P.C0 / P.c0) (2 * P.β0) (div_nonneg P.C0_pos.le P.c0_pos.le)
    (fun ω ζ => P.f0_ratio ω ζ) (fun ω => by simp only [C, p1CovC_f0, f0, P.even]) hx hxD hK ψ hψ
    (fun a t => (hψm a t).1) (fun a t => (hψm a t).2) (m := mp) (fun a ω => rfl) Δ
    (fun n a => ∫ ω in ball (0 : E) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)), mp a ω ^ 2) (fun n a => rfl)
    ⟨Ci, hCi.mono fun n hn a => (mul_le_mul_of_nonneg_left (hJ n a (hK n)) (sq_nonneg _)).trans (hn a)⟩
  -- the β part: `(|Δ_β|m^c_β)^k ≤ (1+B_L)^kΔ_β^k m_β^4` (`m_β ≥ 1`, `k ≤ 4`)
  have hβpt : ∀ n (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ≤
      ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) *
        ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4) := by
    intro n k hk1 hk4 ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := P.menvC_le_mBeta hd w L Kd hL n (hK n) ω
    have hm0 := P.menvC_nonneg w (fun j ω => (psiP_mem (hγ j) ‖ω‖).1.trans_eq (psiP_norm _ ω)) L n P.iβ ω
    have hm1 := one_le_mBeta (d := d) (Kd n : ℝ) d ω
    have h1 : (|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k ≤
        (|Δ n P.iβ| * ((1 + BL) * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω)) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) k
    have h2 : MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ k ≤ MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4 :=
      pow_le_pow_right₀ hm1 hk4
    calc _ ≤ _ := h1
      _ = (1 + BL) ^ k * |Δ n P.iβ| ^ k * MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ k := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hβint : ∀ᶠ n in atTop, ∀ (k : ℕ), 1 ≤ k → k ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n ≤
        ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm * Kd n)) := by
    filter_upwards [hCm] with n hCmn k hk1 hk4
    calc ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n
        ≤ ∫⁻ ω, ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) *
            ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4) ∂C.μT n :=
          lintegral_mono fun ω => hβpt n k hk1 hk4 ω
      _ = ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) * ∫⁻ ω,
            ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
            ∂C.μT n :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 + BL) ^ k * |Δ n P.iβ| ^ k) * ENNReal.ofReal (Cm * Kd n) := by
          gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  set Cm' := max Cm 0
  have hCm' : 0 ≤ Cm' := le_max_right _ _
  have hβbound : ∀ᶠ n in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((|Δ n P.iβ| * P.menvC w L n P.iβ ω) ^ k) ∂C.μT n ≤
        ENNReal.ofReal ((1 + BL) ^ k * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (k - 2)) := by
    filter_upwards [hΔβK, hβint] with n hn hβn k hk2 hk4
    refine (hβn k (by omega) hk4).trans (ENNReal.ofReal_le_ofReal ?_)
    have hK0 : (0:ℝ) ≤ Kd n := Nat.cast_nonneg _
    have h1 : Cm * Kd n ≤ Cm' * Kd n := mul_le_mul_of_nonneg_right (le_max_left _ _) hK0
    have hpow : |Δ n P.iβ| ^ k = |Δ n P.iβ| ^ 2 * |Δ n P.iβ| ^ (k - 2) := by
      rw [← pow_add]; congr 1; omega
    have hsq : |Δ n P.iβ| ^ 2 = Δ n P.iβ ^ 2 := sq_abs _
    calc (1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm * Kd n)
        ≤ (1 + BL) ^ k * |Δ n P.iβ| ^ k * (Cm' * Kd n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + BL) ^ k * Cm' * (Δ n P.iβ ^ 2 * Kd n) * |Δ n P.iβ| ^ (k - 2) := by rw [hpow, hsq]; ring
      _ ≤ (1 + BL) ^ k * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (k - 2) := by gcongr
  -- the other coordinates
  have hpw2 : ∀ n a, a ≠ P.iβ → ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 2) ∂C.μT n =
      ∫⁻ ω, ENNReal.ofReal ((Δ n a * mp a ω) ^ 2) ∂(volume.withDensity (C.DT n)) := fun n a ha => by
    refine lintegral_congr fun ω => ?_
    rw [hmc n a ω ha, mul_pow, mul_pow, sq_abs]
  have hpw4 : ∀ n a, a ≠ P.iβ → ∫⁻ ω, ENNReal.ofReal ((|Δ n a| * P.menvC w L n a ω) ^ 4) ∂C.μT n ≤
      ENNReal.ofReal (Δ n a ^ 2) * ∫⁻ ω, ENNReal.ofReal ((Δ n a * mp a ω) ^ 2)
        ∂(volume.withDensity (C.DT n)) := fun n a ha => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), hmc n a ω ha]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := hψm a ‖ω‖
    have h1 : (Δ n a * mp a ω) ^ 2 ≤ Δ n a ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hm.1 hm.2)
    have : (|Δ n a| * mp a ω) ^ 4 = (Δ n a * mp a ω) ^ 2 * (Δ n a * mp a ω) ^ 2 := by
      rw [show (4:ℕ) = 2 + 2 by rfl, pow_add, mul_pow, mul_pow, sq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine ⟨⟨max Cp ((1 + BL) ^ 2 * Cm' * (Ci / V1)), ?_⟩, fun a => ?_⟩
  · filter_upwards [hCp, hβbound] with n h1 h2 a
    by_cases ha : a = P.iβ
    · subst ha
      refine (h2 2 le_rfl (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact le_max_right _ _
    · rw [hpw2 n a ha]
      exact (h1 a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · by_cases ha : a = P.iβ
    · subst ha
      have hlim : Tendsto (fun n => ENNReal.ofReal ((1 + BL) ^ 4 * Cm' * (Ci / V1) * |Δ n P.iβ| ^ (4 - 2)))
          atTop (𝓝 0) := by
        have h := (((hΔ P.iβ).abs).pow (4 - 2)).const_mul ((1 + BL) ^ 4 * Cm' * (Ci / V1))
        simpa using ENNReal.tendsto_ofReal h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [hβbound] with n h
      exact h 4 (by norm_num) le_rfl
    · have hlim : Tendsto (fun n => ENNReal.ofReal (Δ n a ^ 2) * ENNReal.ofReal Cp) atTop (𝓝 0) := by
        have h := ENNReal.tendsto_ofReal (((hΔ a).pow 2))
        rw [show (0:ℝ) ^ 2 = 0 by norm_num, ENNReal.ofReal_zero] at h
        simpa using ENNReal.Tendsto.mul_const h (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [hCp] with n h
      refine (hpw4 n a ha).trans ?_
      have := h a
      gcongr

set_option maxHeartbeats 1600000 in
theorem rates_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    (hK1 : ∀ n, 1 ≤ Kd n) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (Δβ : ℕ → ℝ)
    (hΔ0 : ∀ n, 0 ≤ Δβ n) (hβA : ∀ A : ℝ, Tendsto (fun n => Δβ n * (1 + A * Real.log (Kd n))) atTop (𝓝 0))
    {C0 : ℝ} (hC0 : 0 < C0) {Bp A0 : ℝ} (hA0 : 1 ≤ A0) (hBA : Bp - A0 * (8 * bbarP P.β0 d) < 0) :
    (∀ n, 0 ≤ cutP (2 * C0) L n) ∧ (∀ᶠ n in atTop, cutP (2 * C0) L n ≤ bbarP P.β0 d) ∧
    0 < bbarP P.β0 d ∧
    (d : ℝ) < 2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d) ∧
    Tendsto (fun n => (Kd n : ℝ) ^ A0) atTop atTop ∧
    (∀ n, cutP (2 * C0) L n * Real.log (1 + (Kd n : ℝ) ^ A0) ≤
      2 * C0 * (Real.log 2 + A0 * d * (1 + BL))) ∧
    Tendsto (fun n => (Kd n : ℝ) ^ Bp * ((Kd n : ℝ) ^ A0) ^
      ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)))) atTop (𝓝 0) ∧
    Tendsto (fun n => |Δβ n| * (1 + Real.log (1 + (Kd n : ℝ) ^ A0) + |L n|)) atTop (𝓝 0) ∧
    Tendsto (fun n => Δβ n * L n) atTop (𝓝 0) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, T * |Δβ n| ≤ cutP C0 L n) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβd : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hbb : 0 < bbarP P.β0 d := by unfold bbarP; linarith
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  have hlogK : ∀ n, 0 ≤ Real.log (Kd n) := fun n => Real.log_nonneg (by exact_mod_cast hK1 n)
  have hLabs : ∀ n, |L n| ≤ Real.log (Kd n) / d + BL := fun n => by
    have := abs_sub_abs_le_abs_sub (L n) (Real.log (Kd n) / d)
    rw [abs_of_nonneg (div_nonneg (hlogK n) hdR.le)] at this
    linarith [hL n]
  -- the cut tends to zero
  have hLinf : Tendsto L atTop atTop := by
    have h1 : Tendsto (fun n => Real.log (Kd n) / d - BL) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp hK).atTop_div_const hdR)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have := hL n; rw [abs_le] at this; linarith
  have hmax : Tendsto (fun n => max (L n) 1) atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hLinf
  have hcut : ∀ C : ℝ, Tendsto (cutP C L) atTop (𝓝 0) := fun C => by
    have := hmax.inv_tendsto_atTop.const_mul C
    rw [mul_zero] at this
    exact this.congr fun n => by simp [cutP, div_eq_mul_inv]
  set Cc := 1 + Real.log 2 + BL
  have hCc : 1 ≤ Cc := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); simp only [Cc]; linarith
  set A := A0 + 1 / d
  have hkey : ∀ n, 1 + Real.log (1 + (Kd n : ℝ) ^ A0) + |L n| ≤ Cc * (1 + A * Real.log (Kd n)) ∧
      max (L n) 1 ≤ Cc * (1 + A * Real.log (Kd n)) := fun n => by
    have h1 := log_band_le (K := (Kd n : ℝ)) (by exact_mod_cast hK1 n) (by linarith : 0 ≤ A0)
    have h2 := hLabs n
    have h3 := hlogK n
    have hA : 0 ≤ A := by positivity
    have h4 : Cc + A * Real.log (Kd n) ≤ Cc * (1 + A * Real.log (Kd n)) := by
      have := mul_le_mul_of_nonneg_right hCc (mul_nonneg hA h3); nlinarith
    have e : Real.log (Kd n) / d = 1 / d * Real.log (Kd n) := by ring
    constructor
    · simp only [Cc, A] at h4 ⊢; rw [e] at h2; nlinarith
    · have : max (L n) 1 ≤ 1 + |L n| := max_le (by linarith [le_abs_self (L n)]) (by linarith [abs_nonneg (L n)])
      have h5 : A0 * Real.log (Kd n) ≥ 0 := mul_nonneg (by linarith) h3
      simp only [Cc, A] at h4 ⊢; rw [e] at h2
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
  have hlimA := (hβA A).const_mul Cc
  rw [mul_zero] at hlimA
  refine ⟨fun n => div_nonneg (by linarith) (by positivity), (hcut (2 * C0)).eventually (ge_mem_nhds hbb), hbb,
    ?_, ?_, fun n => ?_, ?_, ?_, ?_, fun T => ?_⟩
  · unfold bbarP; linarith
  · exact (tendsto_rpow_atTop (by linarith)).comp hK
  · -- the band condition
    have hm1 : 1 ≤ max (L n) 1 := le_max_right _ _
    have h1 := log_band_le (K := (Kd n : ℝ)) (by exact_mod_cast hK1 n) (by linarith : 0 ≤ A0)
    have hlogL : Real.log (Kd n) ≤ d * (max (L n) 1 + BL) := by
      have := hL n; rw [abs_le] at this
      have h' : Real.log (Kd n) / d ≤ max (L n) 1 + BL := by linarith [le_max_left (L n) 1]
      rwa [div_le_iff₀ hdR, mul_comm] at h'
    unfold cutP
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hlog0 : 0 ≤ Real.log (1 + (Kd n : ℝ) ^ A0) := Real.log_nonneg (by
      have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0); linarith)
    have hl2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hA0' : 0 ≤ A0 := by linarith
    have : Real.log (1 + (Kd n : ℝ) ^ A0) ≤
        (Real.log 2 + A0 * d * (1 + BL)) * max (L n) 1 := by
      calc Real.log (1 + (Kd n : ℝ) ^ A0) ≤ Real.log 2 + A0 * Real.log (Kd n) := h1
        _ ≤ Real.log 2 + A0 * (d * (max (L n) 1 + BL)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA0' hdR.le) hBL]
    nlinarith
  · -- the rate
    refine rate_pow hK ?_
    have h8 : (d : ℝ) - (2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)) = -(8 * bbarP P.β0 d) := by
      unfold bbarP; ring
    rw [h8]
    linarith
  · refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (Kd n : ℝ) ^ A0 by
        have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0); linarith)
      have := abs_nonneg (L n); linarith)) (fun n => ?_) hlimA
    rw [abs_of_nonneg (hΔ0 n), mul_comm Cc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hkey n).1.trans (le_of_eq (mul_comm _ _))) (hΔ0 n)
  · refine squeeze_zero_norm (fun n => ?_) hlimA
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ0 n), mul_comm Cc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hΔ0 n)
    have h := (hkey n).1
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 1 + (Kd n : ℝ) ^ A0 by
      have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0); linarith)
    linarith [mul_comm Cc (1 + A * Real.log (Kd n))]
  · -- `T|Δ_β| ≤ C₀/max(Lₙ,1)`
    have hlim : Tendsto (fun n => |T| * (Δβ n * max (L n) 1)) atTop (𝓝 0) := by
      have : Tendsto (fun n => Δβ n * max (L n) 1) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => mul_nonneg (hΔ0 n) (by positivity)) (fun n => ?_) hlimA
        rw [mul_comm Cc, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hkey n).2.trans (le_of_eq (mul_comm _ _))) (hΔ0 n)
      simpa using this.const_mul |T|
    filter_upwards [hlim.eventually (ge_mem_nhds hC0)] with n hn
    unfold cutP
    rw [le_div_iff₀ (by positivity : (0:ℝ) < max (L n) 1), abs_of_nonneg (hΔ0 n)]
    calc T * Δβ n * max (L n) 1 ≤ |T| * (Δβ n * max (L n) 1) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self T)
            (hΔ0 n)) (by positivity)
      _ ≤ C0 := hn

/-! ## Polynomial separation -/

/-- **`lem:tr-sigma`(d) for points at least `K^{-A₁}` apart** (`ass:info`, smoothness unknown): `k_Tf₀ ≤ f₀·C_k·Kp n`
with `Kp n = K^{B}` for large `n`. -/
theorem dens_sep_56p (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) {A1 : ℝ}
    (hsep : ∀ᶠ n in atTop, ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A1) ≤ dist (x n j) (x n k)) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∃ Kp : ℕ → ℝ, (∀ n, 0 ≤ Kp n) ∧ ∃ Bp : ℝ, (∀ᶠ n in atTop, Kp n = (Kd n : ℝ) ^ Bp) ∧
      ∀ n ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp n) := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβd : (d : ℝ) ≤ 2 * P.β0 := P.dim_lt.le
  obtain ⟨cW, hcW, hk⟩ := gramDens_le_sep (d := d) hd hβd
  have hc0 := P.c0_pos
  set Ck := (cW * P.c0)⁻¹
  -- a separation constant for every design
  have hmin : ∀ n, ∃ s : ℝ, 0 < s ∧ ∀ j k, j ≠ k → s ≤ dist (x n j) (x n k) := fun n => by
    set S := (Finset.univ : Finset (Fin (Kd n) × Fin (Kd n))).filter fun p => p.1 ≠ p.2
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hpm⟩ := S.exists_min_image (fun p => dist (x n p.1) (x n p.2)) hS
      refine ⟨dist (x n p.1) (x n p.2), dist_pos.2 fun h => (Finset.mem_filter.1 hp).2 (hx n h), fun j k hjk => ?_⟩
      exact hpm (j, k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩)
    · exact ⟨1, one_pos, fun j k hjk => (hS ⟨(j, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩⟩).elim⟩
  choose s0 hs0 hs0' using hmin
  set A2 := max A1 (1 / (d : ℝ))
  -- the constant used at stage `n`
  set good : ℕ → Prop := fun n => ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A2) ≤ dist (x n j) (x n k)
  set c : ℕ → ℝ := fun n => if good n then (Kd n : ℝ) ^ (1 / (d : ℝ) - A2) else s0 n * (Kd n : ℝ) ^ (1 / (d : ℝ))
  have hKpos : ∀ n, (0 : ℝ) < Kd n := fun n => by exact_mod_cast hK1 n
  have hcpos : ∀ n, 0 < c n := fun n => by
    simp only [c]; split_ifs
    · exact Real.rpow_pos_of_pos (hKpos n) _
    · exact mul_pos (hs0 n) (Real.rpow_pos_of_pos (hKpos n) _)
  have hcsep : ∀ n j k, j ≠ k → c n * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k) := fun n j k hjk => by
    by_cases hg : good n
    · simp only [c, ite_eq_left hg]
      rw [← Real.rpow_add (hKpos n)]
      refine le_trans (le_of_eq ?_) (hg j k hjk)
      congr 1; ring
    · simp only [c, ite_eq_right hg]
      rw [mul_assoc, ← Real.rpow_add (hKpos n), add_neg_cancel, Real.rpow_zero, mul_one]
      exact hs0' n j k hjk
  set Kp : ℕ → ℝ := fun n => (min (c n) 1 ^ (2 * P.β0 - d))⁻¹ * (Kd n : ℝ) ^ (2 * P.β0 / d)
  refine ⟨Ck, by positivity, Kp, fun n => ?_, (A2 - 1 / d) * (2 * P.β0 - d) + 2 * P.β0 / d, ?_, fun n ω => ?_⟩
  · have : 0 < min (c n) 1 := lt_min (hcpos n) one_pos
    have := hKpos n
    positivity
  · filter_upwards [hsep] with n hn
    have hK1' : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
    have hg : good n := fun j k hjk => le_trans (Real.rpow_le_rpow_of_exponent_le hK1'
      (neg_le_neg (le_max_left _ _))) (hn j k hjk)
    have hcn : c n = (Kd n : ℝ) ^ (1 / (d : ℝ) - A2) := by simp only [c, ite_eq_left hg]
    have hle : c n ≤ 1 := by
      rw [hcn]; exact Real.rpow_le_one_of_one_le_of_nonpos hK1' (by linarith [le_max_right A1 (1 / (d : ℝ))])
    simp only [Kp]
    rw [min_eq_left hle, hcn, ← Real.rpow_mul (hKpos n).le, ← Real.rpow_neg (hKpos n).le,
      ← Real.rpow_add (hKpos n)]
    congr 1; ring
  · refine (hk P.f0 (P.integrable_exp _ _) (fun ω => Real.exp_pos _) (fun ω => by simp only [f0, P.even]) P.c0
      P.c0_pos P.lo (c n) (hcpos n) (Kd n) (hK1 n) (x n) (hx n) (hcsep n) ω).trans (le_of_eq ?_)
    simp only [Ck, Kp]
    rw [mul_inv (cW * P.c0)]; ring

/-! ## The norming `diag(Iₙ)^{-1/2}` from `ass:info` -/

/-- **(i), (ii) of `pa-lem:verify` from `ass:info`** (proof of `nlbetaN_norming` with the information bounds as the
hypothesis). -/
theorem norming_56p (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {c : ℝ} (hc : 0 < c)
    (Hinfo : ∀ᶠ n in atTop, (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ L Kd x hx n a a) ∧
      ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a)) * P.Iβ L Kd x hx n *
        diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a))) u) :
    EigBdd (fun n => diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a)) * P.Iβ L Kd x hx n * diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a))) ∧
    (∀ a, Tendsto (fun n => 1 / √(P.Iβ L Kd x hx n a a)) atTop (𝓝 0)) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, (1 / √(P.Iβ L Kd x hx n a a)) ^ 2 * P.menvβ Kd γ n a ≤ C) ∧
    ∀ A : ℝ, Tendsto (fun n => 1 / √(P.Iβ L Kd x hx n P.iβ P.iβ) * (1 + A * Real.log (Kd n))) atTop (𝓝 0) := by
  classical
  have hd0 : 0 < d := hd
  set I := P.Iβ L Kd x hx
  have hJ : ∀ a, Tendsto (fun n => P.menvβ Kd γ n a) atTop atTop := fun a => P.menvβ_tendsto hd0 Kd γ hγ hK a
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < P.menvβ Kd γ n a := by
    rw [eventually_all]; intro a; exact (hJ a).eventually_gt_atTop 0
  have hIpos : ∀ᶠ n in atTop, ∀ a, 0 < I n a a := by
    filter_upwards [Hinfo, hJpos] with n h1 h2 a
    exact lt_of_lt_of_le (mul_pos hc (h2 a)) (h1.1 a)
  -- `Δ_{ββ}² ≤ (cKₙ|B₁|)⁻¹`
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    infer_instance
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 < V1 := by
    simp only [V1, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hmβ : ∀ n, 1 ≤ Kd n → (Kd n : ℝ) * V1 ≤ P.menvβ Kd γ n P.iβ := fun n hn => by
    have hn' : (1 : ℝ) ≤ Kd n := by exact_mod_cast hn
    rw [← integral_ball_one hd0]
    unfold menvβ mfun
    simp only [ite_eq_right P.τβ.symm, ite_true]
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall) ?_ measurableSet_ball fun ω _ => ?_
    · exact ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) _) |>.mono_set ball_subset_closedBall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω; nlinarith
  have hΔβ : ∀ᶠ n in atTop, (1 / √(I n P.iβ P.iβ)) ^ 2 ≤ 1 / (c * V1 * Kd n) := by
    filter_upwards [Hinfo, hIpos, hK.eventually_ge_atTop 1] with n h1 h2 hn
    have hn' : 1 ≤ Kd n := by exact_mod_cast hn
    rw [div_pow, one_pow, Real.sq_sqrt (h2 _).le]
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_left (hmβ n hn') hc.le
    have := h1.1 P.iβ
    nlinarith
  refine ⟨⟨c, q, hc, ?_⟩, fun a => ?_, ⟨1 / c, ?_⟩, fun A => ?_⟩
  · filter_upwards [Hinfo, hIpos] with n h1 h2 u
    refine ⟨h1.2 u, ?_⟩
    apply quad_le_of_psd_unit_diag
    · have := (P.Iβ_posSemidef L Kd x hx n).mul_mul_conjTranspose_same (diagonal (fun a => 1 / √(I n a a)))
      simpa [diagonal_conjTranspose] using this
    · intro a
      rw [mul_diagonal, diagonal_mul]
      have := h2 a
      have hs : √(I n a a) ≠ 0 := (Real.sqrt_pos.2 this).ne'
      field_simp
      rw [Real.sq_sqrt this.le]
  · have hlim : Tendsto (fun n => 1 / √(c * P.menvβ Kd γ n a)) atTop (𝓝 0) := by
      have : Tendsto (fun n => √(c * P.menvβ Kd γ n a)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((hJ a).const_mul_atTop hc)
      refine (this.inv_tendsto_atTop).congr (fun n => ?_)
      simp [one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [Hinfo, hJpos] with n h1 h2
      have := h2 a
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.sqrt_le_sqrt (h1.1 a)
  · filter_upwards [Hinfo, hIpos, hJpos] with n h1 h2 h3 a
    rw [div_pow, Real.sq_sqrt (h2 a).le, one_pow, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (h2 a) hc]
    linarith [h1.1 a]
  · -- `Δ_{ββ}(1 + A log n) → 0`
    have hlog : Tendsto (fun n => (1 + A * Real.log (Kd n)) / √(Kd n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => (1 + A * Real.log y) / √y) atTop (𝓝 0) := by
        have ha : Tendsto (fun y : ℝ => 1 / √y) atTop (𝓝 0) := by
          have := (Real.tendsto_sqrt_atTop).inv_tendsto_atTop
          refine this.congr fun y => ?_
          simp [one_div]
        have hb : Tendsto (fun y : ℝ => Real.log y / √y) atTop (𝓝 0) := by
          have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with y hy
          rw [Real.sqrt_eq_rpow]
        have := ha.add (hb.const_mul A)
        simp only [add_zero, mul_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        ring
      exact h1.comp hK
    have hlim := hlog.abs.const_mul (1 / √(c * V1))
    rw [abs_zero, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hΔβ, hIpos, hK.eventually_ge_atTop 1] with n h1 h2 hn
    have hn0 : (0 : ℝ) < Kd n := by linarith
    have hΔ : 1 / √(I n P.iβ P.iβ) ≤ 1 / √(c * V1) * (1 / √(Kd n)) := by
      have h3 : 1 / √(I n P.iβ P.iβ) = √((1 / √(I n P.iβ P.iβ)) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
      rw [h3]
      calc √((1 / √(I n P.iβ P.iβ)) ^ 2) ≤ √(1 / (c * V1 * Kd n)) := Real.sqrt_le_sqrt h1
        _ = 1 / √(c * V1) * (1 / √(Kd n)) := by
          rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ c * V1 * Kd n), Real.sqrt_mul (by positivity),
            Real.sqrt_one]
          field_simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(I n P.iβ P.iβ)),
      abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc 1 / √(I n P.iβ P.iβ) * |1 + A * Real.log (Kd n)| ≤ 1 / √(c * V1) * (1 / √(Kd n)) *
          |1 + A * Real.log (Kd n)| := mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)
      _ = _ := by ring


/-! ## The assumptions -/

/-- **`ass:score`(a) with the smoothness unknown, on `U × H'`** (supp/notation.tex l.31-37), only the clauses used:
`U` a neighbourhood of `ϑ₀`, `H'` open and convex, `η₀ ∈ H'`; the score bounds, the second derivatives in `ϑ`
(continuous), and at `ϑ₀` the bounds of `∂_η log f` and `∂_η∂_a log f`. (`ass:ellip` at the truth is in
`NlBetaFamily`.) -/
structure ScoreAss_56p (U : Set (Fin q → ℝ)) (H' : Set (P2Vec r)) (γ : Fin q → ℝ) (γ' C : ℝ)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) : Prop where
  U_nhds : U ∈ 𝓝 P.ϑ0
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  η0_mem : P.η0 ∈ H'
  γ_nonneg : ∀ j, 0 ≤ γ j
  γ_le : ∀ j, 2 * γ j ≤ d
  γ'_gt : (d : ℝ) < 2 * γ'
  Fβ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C
  Fj : ∀ θ ∈ U, ∀ η ∈ H', ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ η ω (Pi.single j 1)| ≤ C * wP (γ j) ω
  D2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ
  D2cont : ∀ η ∈ H', ∀ ω a, ContinuousOn (fun θ => D2ℓ θ η ω a) U
  F2jk : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω j k, j ≠ P.iτ → j ≠ P.iβ → k ≠ P.iτ → k ≠ P.iβ →
    |D2ℓ θ η ω j (Pi.single k 1)| ≤ C * (wP (γ j) ω * wP (γ k) ω)
  F2jβ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω j, j ≠ P.iτ → j ≠ P.iβ →
    |D2ℓ θ η ω j (Pi.single P.iβ 1)| ≤ C * wP (γ j) ω ∧ |D2ℓ θ η ω P.iβ (Pi.single j 1)| ≤ C * wP (γ j) ω
  F2ββ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, |D2ℓ θ η ω P.iβ (Pi.single P.iβ 1)| ≤ C
  nuis : ∀ η ∈ H', ∀ ω, ∃ G : P2Vec r →L[ℝ] ℝ, HasFDerivAt (fun e => P.ℓ P.ϑ0 e ω) G η ∧ ‖G‖ ≤ C * wP γ' ω
  nuisMixed : ∀ η ∈ H', ∀ ω a, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivAt (fun e => P.Dℓ P.ϑ0 e ω (Pi.single a 1)) G η ∧
      ‖G‖ ≤ C * ((if a = P.iτ ∨ a = P.iβ then 1 else wP (γ a) ω) * wP γ' ω)

variable {P}
variable {U : Set (Fin q → ℝ)} {H' : Set (P2Vec r)} {γ : Fin q → ℝ} {γ' C : ℝ}
variable {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

namespace ScoreAss_56p

variable (h : P.ScoreAss_56p U H' γ γ' C D2ℓ)
include h

lemma C_nonneg : 0 ≤ C := (abs_nonneg _).trans (h.Fβ _ (mem_of_mem_nhds h.U_nhds) _ h.η0_mem 0)

lemma Fβlog {θ : Fin q → ℝ} (hθ : θ ∈ U) {η : P2Vec r} (hη : η ∈ H') (ω : E) :
    |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ C + Real.log 2 := by
  have h1 := h.Fβ θ hθ η hη ω
  have h2 := log_one_add_sq_le_52m ‖ω‖ (norm_nonneg ω)
  calc |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)|
      = |(P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) +
          (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `|log(f_{ϑ₀,η}/f_{ϑ₀,η₁})| ≤ C‖η − η₁‖w_{γ'}`. -/
lemma ell_diff {η η₁ : P2Vec r} (hη : η ∈ H') (hη₁ : η₁ ∈ H') (ω : E) :
    |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 η₁ ω| ≤ C * ‖η - η₁‖ * wP γ' ω := by
  choose! G hG using fun e (he : e ∈ H') => h.nuis e he ω
  have := h.H'_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun e he => (hG e he).1.hasFDerivWithinAt) (fun e he => (hG e he).2) hη₁ hη
  rw [Real.norm_eq_abs] at this
  linarith [this, mul_right_comm C (wP γ' ω) ‖η - η₁‖]

lemma score_diff {η η₁ : P2Vec r} (hη : η ∈ H') (hη₁ : η₁ ∈ H') (ω : E) (a : Fin q) :
    |P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 η₁ ω (Pi.single a 1)| ≤
      C * ‖η - η₁‖ * ((if a = P.iτ ∨ a = P.iβ then 1 else wP (γ a) ω) * wP γ' ω) := by
  choose! G hG using fun e (he : e ∈ H') => h.nuisMixed e he ω a
  have := h.H'_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun e he => (hG e he).1.hasFDerivWithinAt) (fun e he => (hG e he).2) hη₁ hη
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq (by ring))

lemma γ'_pos : 0 < γ' := by have := h.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- **The family with the reference nuisance `η ∈ H'`** (`ass:ellip` at `(ϑ₀,η)` from the bound of `∂_η log f`). -/
def reb {η : P2Vec r} (hη : η ∈ H') : NlBetaFamily q r d :=
  P.rebase_52m η (P.c0 * Real.exp (-(C * ‖η - P.η0‖))) (P.C0 * Real.exp (C * ‖η - P.η0‖)) (C + Real.log 2)
    (mul_pos P.c0_pos (Real.exp_pos _))
    (fun ω => by
      have h1 := h.ell_diff hη h.η0_mem ω
      have h2 : C * ‖η - P.η0‖ * wP γ' ω ≤ C * ‖η - P.η0‖ :=
        mul_le_of_le_one_right (mul_nonneg h.C_nonneg (norm_nonneg _)) (wP_le_one h.γ'_pos.le ω)
      have h3 := P.lo ω
      have h4 : Real.exp (P.ℓ P.ϑ0 η ω) = Real.exp (P.ℓ P.ϑ0 P.η0 ω) * Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4, mul_right_comm]
      exact mul_le_mul h3 (Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])) (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun ω => by
      have h1 := h.ell_diff hη h.η0_mem ω
      have h2 : C * ‖η - P.η0‖ * wP γ' ω ≤ C * ‖η - P.η0‖ :=
        mul_le_of_le_one_right (mul_nonneg h.C_nonneg (norm_nonneg _)) (wP_le_one h.γ'_pos.le ω)
      have h3 := P.hi ω
      have h4 : Real.exp (P.ℓ P.ϑ0 η ω) = Real.exp (P.ℓ P.ϑ0 P.η0 ω) * Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4, mul_right_comm P.C0]
      exact mul_le_mul h3 (Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).2])) (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans h3))
    (fun ω => h.Fβlog (mem_of_mem_nhds h.U_nhds) hη ω)

lemma reb_ass {η : P2Vec r} (hη : η ∈ H') : (h.reb hη).ScoreAss_56p U H' γ γ' C D2ℓ where
  U_nhds := h.U_nhds
  H'_open := h.H'_open
  H'_convex := h.H'_convex
  η0_mem := hη
  γ_nonneg := h.γ_nonneg
  γ_le := h.γ_le
  γ'_gt := h.γ'_gt
  Fβ := h.Fβ
  Fj := h.Fj
  D2 := h.D2
  D2cont := h.D2cont
  F2jk := h.F2jk
  F2jβ := h.F2jβ
  F2ββ := h.F2ββ
  nuis := h.nuis
  nuisMixed := h.nuisMixed

/-- The near-region hypotheses at the truth, on a small ball. -/
lemma near {ρ : ℝ} (hρ : 0 < ρ) (hρU : ball P.ϑ0 ρ ⊆ U) :
    P.QuNearF (ball P.ϑ0 ρ) {P.η0} (fun j => wP (γ j)) (q * ρ) (C + Real.log 2) 0 ∧
    P.QuNearF2 (ball P.ϑ0 ρ) {P.η0} (fun j => wP (γ j)) (C + Real.log 2) D2ℓ := by
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hC := h.C_nonneg
  constructor
  · refine ⟨convex_ball _ _, mem_ball_self hρ, fun θ hθ => ?_, fun j ω => wP_nonneg _ ω,
      fun j ω => wP_le_one (h.γ_nonneg j) ω, ?_, ?_, ?_, rfl⟩
    · refine (Finset.sum_le_sum fun a _ => ?_).trans (le_of_eq (by simp : ∑ _a : Fin q, ρ = q * ρ))
      have := (norm_le_pi_norm (θ - P.ϑ0) a).trans (mem_ball_iff_norm.1 hθ).le
      simpa [Real.norm_eq_abs] using this
    · rintro θ hθ _ rfl ω; exact h.Fβlog (hρU hθ) h.η0_mem ω
    · rintro θ hθ _ rfl j h1 h2 ω
      exact (h.Fj θ (hρU hθ) _ h.η0_mem j h1 h2 ω).trans
        (mul_le_mul_of_nonneg_right (by linarith) (wP_nonneg _ ω))
    · rintro _ rfl ω; simp
  · refine QuNearF2.mono_52m (CF := C) (fun j ω => wP_nonneg _ ω) (by linarith) ⟨?_, ?_⟩
    · rintro θ hθ _ rfl ω a; exact h.D2 θ (hρU hθ) _ h.η0_mem ω a
    · rintro θ hθ _ rfl ω a b
      obtain ⟨hτb, hτa⟩ := P.D2_tau_52m (h.D2 θ (hρU hθ) _ h.η0_mem ω a)
      have hn := fun c : Fin q => P.menv2_nonneg (fun j => wP (γ j)) (fun j ω => wP_nonneg _ ω) c ω
      by_cases haτ : a = P.iτ
      · rw [hτa haτ]
        show |(0 : ℝ)| ≤ _
        rw [abs_zero]
        exact mul_nonneg hC (mul_nonneg (hn a) (hn b))
      by_cases hbτ : b = P.iτ
      · subst hbτ; rw [hτb]; simp only [abs_zero]
        exact mul_nonneg hC (mul_nonneg (hn a) (hn _))
      simp only [menv2, haτ, hbτ, ite_false]
      by_cases haβ : a = P.iβ
      · subst haβ
        by_cases hbβ : b = P.iβ
        · subst hbβ; simpa using h.F2ββ θ (hρU hθ) _ h.η0_mem ω
        · simp only [hbβ, ite_true, ite_false, one_mul]
          exact (h.F2jβ θ (hρU hθ) _ h.η0_mem ω b hbτ hbβ).2
      · by_cases hbβ : b = P.iβ
        · subst hbβ; simp only [haβ, ite_true, ite_false, mul_one]
          exact (h.F2jβ θ (hρU hθ) _ h.η0_mem ω a haτ haβ).1
        · simp only [haβ, hbβ, ite_false]
          exact h.F2jk θ (hρU hθ) _ h.η0_mem ω a b haτ haβ hbτ hbβ

end ScoreAss_56p

variable (P)

/-! ## The local hypotheses at the reference nuisance -/

set_option maxHeartbeats 1600000 in
/-- **(F2), (F4), (E) at `(ϑ₀,η₀)`** for a norming with the rates of `ass:info` (`pa-lem:verify`, smoothness unknown). -/
theorem local_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {A1 : ℝ}
    (hsep : ∀ᶠ n in atTop, ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A1) ≤ dist (x n j) (x n k))
    (hΔnn : ∀ n a, 0 ≤ Δ n a) (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβA : ∀ A : ℝ, Tendsto (fun n => Δ n P.iβ * (1 + A * Real.log (Kd n))) atTop (𝓝 0))
    (hiii : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * P.menvβ Kd γ n a ≤ C)
    (hmom : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal (Cm * Kd n)) :
    ∃ Me : ℕ → Fin q → E → ℝ, ∀ Wh : (P.p1CovC L Kd x Δ).Whitening,
      ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me).LocalM ∧
      ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me).RegL4 ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn
        (fun u => ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me).D2r n a u P.η0 y)
        (closedBall 0 T) := by
  have hd0 : 0 < d := hd
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 h.U_nhds
  obtain ⟨hN, hN2⟩ := h.near hρ hρU
  obtain ⟨Ck, hCk, Kp, hKp, Bp, hKpB, hgD⟩ := P.dens_sep_56p hd0 L Kd x Δ hx hK1 hsep
  have hbb : 0 < bbarP P.β0 d := by have := P.dim_lt; unfold bbarP; linarith
  -- the band exponent
  set A0 : ℝ := |Bp| / (8 * bbarP P.β0 d) + 1
  have hA0 : 1 ≤ A0 := by have : 0 ≤ |Bp| / (8 * bbarP P.β0 d) := by positivity
                          simp only [A0]; linarith
  have hBA : Bp - A0 * (8 * bbarP P.β0 d) < 0 := by
    have e : A0 * (8 * bbarP P.β0 d) = |Bp| + 8 * bbarP P.β0 d := by simp only [A0]; field_simp
    rw [e]; linarith [le_abs_self Bp]
  obtain ⟨hb0, hbn, -, hs, hA, hbA, hrate, hΔβ, hβL, hbΔ⟩ :=
    P.rates_56p hd0 L Kd hK hK1 hL (fun n => Δ n P.iβ) (fun n => hΔnn n P.iβ) hβA one_pos hA0 hBA
  obtain ⟨hL2, hL4⟩ := P.nlbetaN_V3_56p hd0 L Kd x Δ hx hK1 hDb hxD γ h.γ_nonneg hL hiii hΔ0 hmom
  have hwm : ∀ j, Measurable (fun ω : E => wP (γ j) ω) := fun j => wP_measurable (γ j)
  have hcut2 : ∀ n, cutP 1 L n ≤ cutP (2 * 1) L n := fun n => by unfold cutP; gcongr; norm_num
  set b := cutP (2 * 1) L
  have hball := P.balls_calU L Δ hρ (subset_refl (ball P.ϑ0 ρ)) hΔ0 hβL b (fun T => (hbΔ T).mono fun n hn =>
    hn.trans (hcut2 n))
  have hrate' : Tendsto (fun n => Kp n * ((Kd n : ℝ) ^ A0) ^
      ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)))) atTop (𝓝 0) :=
    hrate.congr' (hKpB.mono fun n hn => by simp only [hn])
  have hA1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ (Kd n : ℝ) ^ A0 := hA.eventually_ge_atTop 1
  have hrate2 : Tendsto (fun n => Kp n * ((Kd n : ℝ) ^ A0) ^
      ((d : ℝ) - (2 * P.β0 - (2 * bbarP P.β0 d + bbarP P.β0 d)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate'
      (Eventually.of_forall fun n => mul_nonneg (hKp n) (by positivity)) ?_
    filter_upwards [hA1] with n hn
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (hKp n)
  set w : Fin q → E → ℝ := fun j => wP (γ j)
  set Cs := CsN (q * ρ) (C + Real.log 2) 0
  have hCs : 0 ≤ Cs := le_trans zero_le_one (le_max_right _ _)
  have hEig1 : EigBdd (fun _ : ℕ => (1 : Matrix (Fin q) (Fin q) ℝ)) :=
    ⟨1, 1, one_pos, Eventually.of_forall fun n u => by simp [quad]⟩
  have hMm : ∀ n a, Measurable (P.MeC w L Δ b Cs n a) := fun n a => P.measurable_MeC w hwm L Δ b _ n a
  refine ⟨P.MeC w L Δ b Cs, fun Wh => ?_⟩
  have h2 := P.nlbetaN_hF2_56p hd0 L Kd x Δ hN hCk hKp hgD b hb0 hbb.le hbb (by linarith) hbn _ hA1
    (Eventually.of_forall hbA) hrate2 hball hΔ0 hΔβ Wh (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b Cs) 0 0
  have h4 := P.nlbetaN_hF4_56p hd0 L Kd x Δ hN.w0 hN.w1 hwm (Θc := ball P.ϑ0 ρ) (H := {P.η0}) hCs hCk hKp hgD b hb0
    hbb.le hbb hs hbn _ hA (Eventually.of_forall hbA) hrate' hΔ0 hΔβ hEig1 hL2 hL4 Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) 0 0
  have hE := P.nlbetaN_hE_calU L Kd x Δ hN hN2 b hb0 Wh 0 0
  refine ⟨⟨P1CovData.l2_HF2_of_tr Wh h2, (P1CovData.l2_HF4_of_tr Wh hMm h4).1, fun T => ?_⟩,
    P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4, fun T => ?_⟩
  · refine P1CovData.l2_HE_of_tr Wh (𝒰 := P.calU L Δ (ball P.ϑ0 ρ) b) (H := {P.η0}) (kl₁ := 0) (kl₂ := 0)
      (𝒰' := fun _ => closedBall 0 T) ?_
    filter_upwards [hE, hball T] with n hn hb' u hu η hη
    exact hn u (hb' hu) η hη
  · filter_upwards [hball T] with n hn a y
    exact P.continuousOn_D2rN D2ℓ L Δ n a (Θc := ball P.ϑ0 ρ) (fun u hu => (hn hu).1)
      (fun θ hθ ω b' => h.D2 θ (hρU hθ) _ h.η0_mem ω b')
      (fun ω b' => (h.D2cont _ h.η0_mem ω b').mono hρU) y.1

/-! ## The moment of `m_β` at another nuisance value -/

/-- `∫m_β⁴dμ_T ≤ CK` passes from `(ϑ₀,η₀)` to `(ϑ₀,η)`: the design densities are comparable (proof of (B) in
`pa-lem:verify`). -/
theorem moment_reb_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n))
    (hmom : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(P.p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal (Cm * Kd n)) {η : P2Vec r} (hη : η ∈ H') :
    ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂((h.reb hη).p1CovC L Kd x Δ).μT n ≤ ENNReal.ofReal (Cm * Kd n) := by
  obtain ⟨Cm, hCm⟩ := hmom
  set B := C * ‖η - P.η0‖
  set M := Real.exp B / Real.exp (-B)
  have hM : 0 ≤ M := by positivity
  have hr : ∀ ω : E, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ B := fun ω =>
    (h.ell_diff hη h.η0_mem ω).trans (mul_le_of_le_one_right (mul_nonneg h.C_nonneg (norm_nonneg _))
      (wP_le_one h.γ'_pos.le ω))
  have he : ∀ ω : E, (h.reb hη).f0 ω = P.f0 ω * Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) := fun ω => by
    show Real.exp (P.ℓ P.ϑ0 η ω) = Real.exp (P.ℓ P.ϑ0 P.η0 ω) * _
    rw [← Real.exp_add]; congr 1; ring
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  refine ⟨M * Cm, hCm.mono fun n hn => ?_⟩
  have W0 := (P.p1CovC L Kd x Δ).sqrtWhitening hx
  have W1 := ((h.reb hη).p1CovC L Kd x Δ).sqrtWhitening hx
  have hdens : ∀ ω, ((h.reb hη).p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal M * (P.p1CovC L Kd x Δ).DT n ω := fun ω => by
    show ENNReal.ofReal _ ≤ ENNReal.ofReal M * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ?_
    exact gramDens_le_ratio (f₀ := P.f0) (f₁ := (h.reb hη).f0) hf0 (fun ω => Real.exp_pos _) P.f0_meas
      (h.reb hη).f0_meas (P.integrable_exp _ _) ((h.reb hη).integrable_exp _ _) (x n) (W0.W n) (W1.W n)
      (W0.unit n) (W1.unit n) (W0.eq_f0 n) (W1.eq_f0 n) (Real.exp_pos (-B)) (Real.exp_pos B).le
      (fun ω => by
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hr ω)).1])) (hf0 ω).le)
      (fun ω => by
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hr ω)).2])) (hf0 ω).le) ω
  calc ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4) ∂((h.reb hη).p1CovC L Kd x Δ).μT n
      ≤ ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
          ∂(ENNReal.ofReal M • (P.p1CovC L Kd x Δ).μT n) := by
        refine lintegral_mono' ?_ le_rfl
        rw [P1CovData.μT, P1CovData.μT, ← withDensity_smul _ ((P.p1CovC L Kd x Δ).measurable_DT n)]
        exact withDensity_mono (Eventually.of_forall hdens)
    _ = ENNReal.ofReal M * ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
          ∂(P.p1CovC L Kd x Δ).μT n := lintegral_smul_measure _ _
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Cm * Kd n) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hM]; congr 1; ring

/-! ## The nuisance conditions at `η` -/

/-- `Dℓ_{ϑ₀,η}(…)f_{ϑ₀,η} ∈ L¹`: the derivative symbol times `f₀`. -/
lemma DrC_int_56p (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin q) :
    Integrable fun ω : E => P.DrC L Δ n 0 η ω (Pi.single a 1) * P.f0 ω := by
  have h1 := P.integrable_Dℓ_mul_exp_at (P.cptN L Δ n 0) η (P.cclm (L n) (Δ n) (Pi.single a 1))
  refine h1.congr (Eventually.of_forall fun ω => ?_)
  have hf : P.f0 ω ≠ 0 := (Real.exp_pos _).ne'
  show _ = (Real.exp (P.ℓ (P.cptN L Δ n 0) η ω) / P.f0 ω) *
    P.Dℓ (P.cptN L Δ n 0) η ω (P.cclm (L n) (Δ n) (Pi.single a 1)) * P.f0 ω
  field_simp

/-- **The hypotheses of `thm:lk-main`(c) at `η ∈ H'`** (the integrated bounds of (N)). -/
theorem hypC_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hΔnn : ∀ n a, 0 ≤ Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (Me : ℕ → Fin q → E → ℝ) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (hE : ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me).HE (fun _ => closedBall 0 0) {P.η0})
    {η : P2Vec r} (hη : η ∈ H') :
    ∃ C₀ : ℝ, ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me).HypCL4 (wN γ') C₀ d η
      (fun n a p => P.DrC L Δ n 0 η p.1 (Pi.single a 1)) (fun n a => Δ n a) := by
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := P.DrC L Δ) (D2rE := P.D2rN D2ℓ L Δ)
    (P.nlbetaN_dens hd L Kd x Δ hDb hx hxD) Me
  set B := C * ‖η - P.η0‖
  have hB : 0 ≤ B := mul_nonneg h.C_nonneg (norm_nonneg _)
  set g : E → ℝ := fun ω => P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω
  have hw0 : ∀ ω : E, 0 ≤ wP γ' ω := fun ω => wP_nonneg _ ω
  have hw1 : ∀ ω : E, wP γ' ω ≤ 1 := fun ω => wP_le_one h.γ'_pos.le ω
  have hgw : ∀ ω, |g ω| ≤ B * wP γ' ω := fun ω => h.ell_diff hη h.η0_mem ω
  have hg1 : ∀ ω, |g ω| ≤ B := fun ω => (hgw ω).trans (mul_le_of_le_one_right hB (hw1 ω))
  set K1 : ℝ := Real.exp B * B
  have hK1 : 0 ≤ K1 := by positivity
  have hrb : ∀ ω : E, |Real.exp (g ω) - 1| ≤ K1 * wP γ' ω := fun ω =>
    (abs_exp_sub_one_le _).trans (by
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 (hg1 ω)) (hgw ω) (abs_nonneg _) (Real.exp_pos _).le)
  have hr : ∀ n p, R.r n 0 η p = Real.exp (g p.1) - 1 := fun n p => by
    show Real.exp (P.ℓ (P.cptN L Δ n 0) η p.1) / P.f0 p.1 - 1 = _
    rw [P.cptN_zero, f0, ← Real.exp_sub]
  have hrm : ∀ n, AEStronglyMeasurable (R.r n 0 η) (R.ν n) := fun n =>
    ((((P.p1CovC L Kd x Δ).F_meas n 0 η).div P.f0_meas).sub_const 1 |>.comp measurable_fst).aestronglyMeasurable
  refine ⟨C₀, ⟨fun n => measurable_norm.comp measurable_fst, hrm,
    fun n a => ((P.DrC_meas_at L Δ n a 0 η).comp measurable_fst).aestronglyMeasurable, h5,
    l2Rep_HW h.γ'_gt Me, ⟨Real.exp (-B), Real.exp B, Real.exp_pos _, Eventually.of_forall fun n i => ?_⟩, hΔ0,
    hΔnn, ⟨K1 + Real.exp B * B, by positivity, ?_⟩⟩⟩
  · refine R.eigen_of_range (B := K1) ⟨hrm n, ae_of_all _ fun p => ?_⟩ (ae_of_all _ fun p => ?_) i
    · rw [hr n p]; exact (hrb p.1).trans (mul_le_of_le_one_right hK1 (hw1 _))
    · rw [hr n p, add_sub_cancel]
      exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 (hg1 p.1)).1]),
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (hg1 p.1)).2])⟩
  · filter_upwards [hE] with n hEn p
    have hE' := hEn 0 (mem_closedBall_self le_rfl) P.η0 rfl
    have hρ : wN γ' (R.ρ n p) = wP γ' p.1 := (wP_eq_wN γ' p.1).symm
    have hw := hw0 p.1
    have hK2 : 0 ≤ Real.exp B * B := by positivity
    refine ⟨?_, fun a => ?_⟩
    · rw [hr n p, hρ]
      exact (hrb p.1).trans (mul_le_mul_of_nonneg_right (by linarith) hw)
    · have hM : |P.DrC L Δ n 0 P.η0 p.1 (Pi.single a 1)| ≤ Me n a p.1 := (hE' p).2.2.1 a
      rw [hρ]
      show |P.DrC L Δ n 0 η p.1 (Pi.single a 1) - P.DrC L Δ n 0 P.η0 p.1 (Pi.single a 1)| ≤
        (K1 + Real.exp B * B) * ((Me n a p.1 + Δ n a) * wP γ' p.1)
      set ω := p.1
      set s0 := P.DrC L Δ n 0 P.η0 ω (Pi.single a 1) with hs0
      set c := (if a = P.iβ then 2 * L n else 0)
      have e0 : s0 = Δ n a * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1) + c) := by
        rw [hs0, P.DrC_single_eta, P.cptN_zero, f0, div_self (Real.exp_pos _).ne', one_mul]
      have e1 : P.DrC L Δ n 0 η ω (Pi.single a 1) = Real.exp (g ω) *
          (s0 + Δ n a * (P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1))) := by
        rw [P.DrC_single_eta, P.cptN_zero, f0, ← Real.exp_sub, e0]; ring
      have hsd : |P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)| ≤ B * wP γ' ω := by
        refine (h.score_diff hη h.η0_mem ω a).trans (mul_le_mul_of_nonneg_left ?_ hB)
        refine mul_le_of_le_one_left hw ?_
        split_ifs
        · exact le_rfl
        · exact wP_le_one (h.γ_nonneg a) ω
      have hM0 : 0 ≤ Me n a ω := (abs_nonneg _).trans hM
      have hΔa := hΔnn n a
      have e2 : P.DrC L Δ n 0 η ω (Pi.single a 1) - s0 = (Real.exp (g ω) - 1) * s0 + Real.exp (g ω) * (Δ n a *
          (P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1))) := by rw [e1]; ring
      rw [e2]
      have t1 : |(Real.exp (g ω) - 1) * s0| ≤ K1 * wP γ' ω * Me n a ω := by
        rw [abs_mul]; exact mul_le_mul (hrb ω) hM (abs_nonneg _) (by positivity)
      have t2 : |Real.exp (g ω) * (Δ n a * (P.Dℓ P.ϑ0 η ω (Pi.single a 1) - P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)))| ≤
          Real.exp B * (Δ n a * (B * wP γ' ω)) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hΔa]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hg1 ω)))
          (mul_le_mul_of_nonneg_left hsd hΔa) (by positivity) (Real.exp_pos _).le
      refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      have p1 : 0 ≤ K1 * (Δ n a * wP γ' ω) := by positivity
      have p2 : 0 ≤ Real.exp B * B * (Me n a ω * wP γ' ω) := by positivity
      nlinarith

/-- `u ↦ Σₙ(u,η)` is continuous (dominated convergence, `locDom`). -/
theorem continuous_Sig_56p (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (η : P2Vec r) : Continuous fun u => (P.p1CovC L Kd x Δ).Sig n u η := by
  have hp : Continuous fun u : Fin q → ℝ => P.cptN L Δ n u := by unfold cptN; fun_prop
  have hℓ : ∀ ω, Continuous fun θ => P.ℓ θ η ω := fun ω =>
    continuous_iff_continuousAt.2 fun θ => (P.d1 θ η ω).continuousAt
  refine continuous_specCov_of_dominated (μ := volume) (x n)
    (w := fun u ω => Real.exp (P.ℓ (P.cptN L Δ n u) η ω))
    (fun u => (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable)
    (fun ω => Real.continuous_exp.comp ((hℓ ω).comp hp)) fun u₀ => ?_
  obtain ⟨ε, hε, Kc, s', hs', hK⟩ := P.locDom (P.cptN L Δ n u₀) η
  refine ⟨fun ω => Kc * (1 + ‖ω‖) ^ (-s'),
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs')).const_mul Kc, ?_⟩
  filter_upwards [hp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with u hu ω
  rw [abs_of_pos (Real.exp_pos _)]
  exact (hK _ hu ω).1

/-! ## One-step estimator, unbounded envelopes -/

/-- **One-step estimator from an `L²` representation at `η*` with unbounded envelopes** (`onestep_of_l2RepAt` with
`RegL4` in place of `Reg`); also the uniform information approximation at `η*`. -/
theorem onestep_L4_56p {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {Y : Type*} [MeasurableSpace Y] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper X C) (hd : C.IsDeriv) {R : L2Rep q N m Y} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (h0 : GaussCond0 C) (hη0 : NuisCondEigen C C.η₀) (hηs : NuisCondEigen C R.η₀)
    (hEig : EigBdd (fun n => X.Γ n X.η₀)) :
    X.InfoUnif R.η₀ ∧
    ∀ {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ}, BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
    ∀ {Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ},
    (∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) R.η₀ i j)) →
    ∀ {η : N}, NuisCondEigen C η →
    ExpandsUnder X (oneStepEst X.sc Ihat T R.η₀) η η ∧ AttainsAt X (oneStepEst X.sc Ihat T R.η₀) η := by
  have hH := fun η => hypC_trivRep (d := 0) hEig η
  have hc1X := c1_of_cov_eigen hX h0 hηs _ (hH R.η₀)
  have hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0) := by
    intro i j
    have := hc1X i j
    rwa [hX.Γ_eq, hX.η₀_eq] at this
  have hs := L2Rep.scoreUnifHS_L4 hX hd hW hL hR hC2 hηs hc1
  have hsX := unifScoreApprox_whitened_iff.1 (hs.toWithin.unifScoreApprox hX.isGaussianExper)
  have hinfo : X.InfoUnif R.η₀ := by
    intro T' ε hε
    filter_upwards [L2Rep.infoField_unif_L4 hd hW hL hR hc1 T' ε hε] with n hn u hu i j
    rw [hX.I_eq, hX.Γ_eq, hX.η₀_eq]
    exact hn u hu i j
  refine ⟨hinfo, fun {T} hT {Ihat} hadm {η} hη => ?_⟩
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have e0 := expandsUnder_oneStepEst_of_unif hEig hZ hsX hinfo hT hadm
  have hη0' : NuisCondEigen C X.η₀ := hX.η₀_eq ▸ hη0
  have e1 := c5_of_cov_eigen hX hη0' hη _ (hH _) (hH η) _ e0
  exact ⟨e1, c5_attains_of_cov_eigen hX h0 hη _ (hH η) e1⟩

/-! ## The model and `ass:info` -/

/-- The Gaussian experiment of the (noise-free) data at the design points `x n 0, …, x n (K_n - 1)`, in coordinates
centred at `Lsc = (log K_n)/d` and normed by `Δₙ = diag(Iₙ)^{-1/2}`: `P_{u,η} = N(0,Σ[f_{ϑ(u),η}])` with
`ϑ(u)^c = ϑ₀ + Δₙu`. -/
def covC_56p (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) :
    CovData Kd q (P2Vec r) :=
  (P.p1CovC (fun n => Real.log (Kd n) / d) Kd x (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx)).toCovData hx
    (P.p1CovC_pos _ Kd x _) (P.DrC (fun n => Real.log (Kd n) / d) (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx))

/-- **`ass:info`, smoothness unknown** (supp/notation.tex l.51-54): for large `n`, `I_{n,aa} ≥ c∫_{|ω|<K^{1/d}}m_a²`,
the smallest eigenvalue of `Γₙ = ΔₙIₙΔₙ` is at least `c`, `∫m_β⁴dμ_T ≤ CK`, and the points are at least `K^{-A}`
apart. `Iₙ` is the Fisher information in centred coordinates (`Iβ`). -/
structure InfoAss_56p (γ : Fin q → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) : Prop where
  info : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n a a) ∧
    ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ quad (diagonal (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n) *
      P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n * diagonal (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n)) u
  moment : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume (x n) P.f0 ω)) ≤ ENNReal.ofReal (Cm * Kd n)
  sep : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A) ≤ dist (x n j) (x n k)

/-- `Σ'ₐ(η)` does not depend on the reference nuisance. -/
lemma dSig_reb_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {ηs : P2Vec r} (hηs : ηs ∈ H') (n : ℕ) (η : P2Vec r) (a : Fin q) :
    ((h.reb hηs).p1CovC L Kd x Δ).dSigE ((h.reb hηs).DrC L Δ) n η a = (P.p1CovC L Kd x Δ).dSigE (P.DrC L Δ) n η a := by
  unfold P1CovData.dSigE
  congr 1
  funext ω
  have hf : P.f0 ω ≠ 0 := (Real.exp_pos _).ne'
  have hf' : (h.reb hηs).f0 ω ≠ 0 := (Real.exp_pos _).ne'
  show (Real.exp (P.ℓ (P.cptN L Δ n 0) η ω) / (h.reb hηs).f0 ω) *
      P.Dℓ (P.cptN L Δ n 0) η ω (P.cclm (L n) (Δ n) (Pi.single a 1)) * (h.reb hηs).f0 ω =
    (Real.exp (P.ℓ (P.cptN L Δ n 0) η ω) / P.f0 ω) *
      P.Dℓ (P.cptN L Δ n 0) η ω (P.cclm (L n) (Δ n) (Pi.single a 1)) * P.f0 ω
  field_simp

set_option maxHeartbeats 3200000 in
/-- **The conditions of `thm:lk-main`(a)–(c) at every `η ∈ H'`, and the `L²` representation at every `η* ∈ H'`** -/
theorem conds_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hI : P.InfoAss_56p γ Kd x hx) :
    EigBdd (fun n => (P.covC_56p Kd x hx).info n P.η0) ∧ GaussCond0 (P.covC_56p Kd x hx) ∧
    (∀ η ∈ H', NuisCondEigen (P.covC_56p Kd x hx) η) ∧
    ∀ ηs ∈ H', ∃ (R : L2Rep q (P2Vec r) Kd (E × Fin 2)) (V : ∀ n, Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ),
      R.η₀ = ηs ∧ R.WhitensAt (P.covC_56p Kd x hx).Sig V ∧ R.LocalM ∧ R.RegL4 ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn (fun u => R.D2r n a u R.η₀ y) (closedBall 0 T) := by
  set L : ℕ → ℝ := fun n => Real.log (Kd n) / d
  set Δ := P.ΔP L Kd x hx with hΔ
  obtain ⟨⟨c, hc, Hinfo⟩, hmom, ⟨A1, hsep⟩⟩ := hI
  obtain ⟨hEig, hΔ0, hiii, hβA⟩ := P.norming_56p hd L Kd x hx γ (fun b => ⟨h.γ_nonneg b, h.γ_le b⟩) hK hc Hinfo
  have hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ 0 := fun n => by simp [L]
  have hΔnn : ∀ n a, 0 ≤ Δ n a := fun n a => by simp only [hΔ, ΔP]; positivity
  have hEig' : EigBdd (fun n => (P.covC_56p Kd x hx).info n P.η0) := by
    have e : (fun n => (P.covC_56p Kd x hx).info n P.η0) =
        fun n => diagonal (Δ n) * P.Iβ L Kd x hx n * diagonal (Δ n) := funext fun n => P.info_scale L Kd x hx Δ n
    rw [e]; exact hEig
  -- the representation based at any `ηs`
  have hloc : ∀ ηs (hηs : ηs ∈ H'), ∃ Me : ℕ → Fin q → E → ℝ, ∀ Wh : ((h.reb hηs).p1CovC L Kd x Δ).Whitening,
      (((h.reb hηs).p1CovC L Kd x Δ).l2Rep Wh ((h.reb hηs).DrC L Δ) ((h.reb hηs).D2rN D2ℓ L Δ) Me).LocalM ∧
      (((h.reb hηs).p1CovC L Kd x Δ).l2Rep Wh ((h.reb hηs).DrC L Δ) ((h.reb hηs).D2rN D2ℓ L Δ) Me).RegL4 ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn (fun u => (((h.reb hηs).p1CovC L Kd x Δ).l2Rep Wh
        ((h.reb hηs).DrC L Δ) ((h.reb hηs).D2rN D2ℓ L Δ) Me).D2r n a u ηs y) (closedBall 0 T) := fun ηs hηs =>
    (h.reb hηs).local_56p (h.reb_ass hηs) hd L Kd x Δ hx hK1 hK hL hDb hxD hsep hΔnn hΔ0 hβA hiii
      (P.moment_reb_56p h L Kd x Δ hx hmom hηs)
  obtain ⟨Me, hMe⟩ := P.local_56p h hd L Kd x Δ hx hK1 hK hL hDb hxD hsep hΔnn hΔ0 hβA hiii hmom
  set Wh := (P.p1CovC L Kd x Δ).sqrtWhitening hx
  obtain ⟨hLM, hR, -⟩ := hMe Wh
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me
  have hdrm : ∀ n η a, Measurable fun ω => P.DrC L Δ n 0 η ω (Pi.single a 1) := fun n η a => P.DrC_meas_at L Δ n a 0 η
  have hdri : ∀ n η a, Integrable fun ω => P.DrC L Δ n 0 η ω (Pi.single a 1) * (P.p1CovC L Kd x Δ).f0 ω :=
    fun n η a => P.DrC_int_56p L Δ n η a
  -- `NuisCondEigen` at `η`
  have key : ∀ η ∈ H', GaussCond0 (P.covC_56p Kd x hx) ∧ NuisCondEigen (P.covC_56p Kd x hx) η := fun η hη => by
    obtain ⟨C₀, hC⟩ := P.hypC_56p h hd L Kd x Δ hx hDb hxD hΔnn hΔ0 Me Wh (hLM.2.2 0) hη
    have hRM := R.repMatConcl_L4c (H := {η}) (fun e n a p => P.DrC L Δ n 0 e p.1 (Pi.single a 1))
      (fun _ n a => Δ n a) hLM hR (by rintro _ rfl; exact hC)
    have h0 : P1PaperHyp0L2 (P.covC_56p Kd x hx) Wh.W R.E R.D R.Eeta R.Beta {η} :=
      ⟨fun n => ⟨Wh.unit n, Wh.eq n⟩,
        fun n u => ((P1CovData.l2Rep_whitens (Wh := Wh) (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me) n).2.2 u P.η0,
        Eventually.of_forall fun n a => P1CovData.whiten_dSigE Wh hdrm hdri n P.η0 a, hRM⟩
    refine ⟨gaussCond0_of_repMatL2 h0, nuisCondEigen_of_repMatL2 h0 ⟨rfl,
      fun n => ((P1CovData.l2Rep_whitens (Wh := Wh) (P.DrC L Δ) (P.D2rN D2ℓ L Δ) Me) n).2.2 0 η,
      Eventually.of_forall fun n a => P1CovData.whiten_dSigE Wh hdrm hdri n η a, ?_⟩⟩
    obtain ⟨Me', hMe'⟩ := hloc η hη
    set Ps := h.reb hη
    set Wh' := (Ps.p1CovC L Kd x Δ).sqrtWhitening hx
    obtain ⟨hL', hR', -⟩ := hMe' Wh'
    set R' := (Ps.p1CovC L Kd x Δ).l2Rep Wh' (Ps.DrC L Δ) (Ps.D2rN D2ℓ L Δ) Me'
    have hRM' := R'.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) (H := (∅ : Set (P2Vec r))) hL' hR'
      (fun _ h => h.elim)
    refine ⟨R'.E, R'.D, Wh'.W, R'.Eeta, R'.Beta, fun n => ⟨Wh'.unit n, Wh'.eq n⟩,
      fun n u => ((P1CovData.l2Rep_whitens (Wh := Wh') (Ps.DrC L Δ) (Ps.D2rN D2ℓ L Δ) Me') n).2.2 u η,
      Eventually.of_forall fun n a => ?_, hRM'⟩
    have hb := P1CovData.whiten_dSigE (D2rE := Ps.D2rN D2ℓ L Δ) (Me := Me') Wh'
      (fun n η a => Ps.DrC_meas_at L Δ n a 0 η) (fun n η a => Ps.DrC_int_56p L Δ n η a) n η a
    rw [P.dSig_reb_56p h L Kd x Δ hη n η a] at hb
    exact hb
  refine ⟨hEig', (key _ h.η0_mem).1, fun η hη => (key η hη).2, fun ηs hηs => ?_⟩
  obtain ⟨Me', hMe'⟩ := hloc ηs hηs
  set Ps := h.reb hηs
  set Wh' := (Ps.p1CovC L Kd x Δ).sqrtWhitening hx
  obtain ⟨hL', hR', hC2⟩ := hMe' Wh'
  exact ⟨(Ps.p1CovC L Kd x Δ).l2Rep Wh' (Ps.DrC L Δ) (Ps.D2rN D2ℓ L Δ) Me', Wh'.W, rfl,
    L2Rep.whitensAt_of_whitensCov (P1CovData.l2Rep_whitens (Wh := Wh') (Ps.DrC L Δ) (Ps.D2rN D2ℓ L Δ) Me'),
    hL', hR', hC2⟩

/-- The entries of the exact information field are measurable in `u`. -/
theorem measurable_infoField_56p {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) {n : ℕ} {η : N}
    (hS : Continuous fun u => C.Sig n u η) (i j : Fin q) : Measurable fun u => C.infoField n u η i j := by
  have hsc := C.measurable_scoreField hS
  have hpdf := (CovData.continuous_pdf hS (fun u => C.Sig_pd n u η)).measurable
  set pd : (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → ℝ := fun u y =>
    GaussianLean.Density.mvGaussianPDFReal (C.Sig n u η) y with hpd
  set sc : (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ := fun u y => C.scoreField n u η y with hscd
  have hpos : ∀ u y, 0 ≤ pd u y := fun u y => by
    simp only [hpd]; unfold GaussianLean.Density.mvGaussianPDFReal
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (C.Sig_pd n u η).det_pos.le _)) (Real.exp_pos _).le
  have hm : ∀ u, Measurable (pd u) := fun u => by
    have h0 : Measurable fun p : (Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n)) => pd p.1 p.2 := hpdf
    exact h0.of_uncurry_left (f := pd) (x := u)
  have e : ∀ u, C.infoField n u η i j = ∫ y, pd u y * (sc u y i * sc u y j) := fun u => by
    have h1 : C.infoField n u η i j = ∫ y, sc u y i * sc u y j ∂(ProbabilityTheory.multivariateGaussian 0 (C.Sig n u η)) := rfl
    have h2 : ProbabilityTheory.multivariateGaussian 0 (C.Sig n u η) = volume.withDensity fun y => ENNReal.ofReal (pd u y) :=
      GaussianLean.Density.multivariateGaussian_eq_withDensity (C.Sig_pd n u η)
    rw [h1, h2, integral_withDensity_eq_integral_toReal_smul (hm u).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show (ENNReal.ofReal (pd u y)).toReal • _ = _
    rw [ENNReal.toReal_ofReal (hpos u y), smul_eq_mul]
  have h1 : Measurable fun p : (Fin q → ℝ) × EuclideanSpace ℝ (Fin (m n)) =>
      pd p.1 p.2 * (sc p.1 p.2 i * sc p.1 p.2 j) :=
    hpdf.mul ((Measurable.eval (a := i) hsc).mul (Measurable.eval (a := j) hsc))
  have h2 : StronglyMeasurable fun u => ∫ y, pd u y * (sc u y i * sc u y j) :=
    StronglyMeasurable.integral_prod_right (f := fun u y => pd u y * (sc u y i * sc u y j)) h1.stronglyMeasurable
  rw [show (fun u => C.infoField n u η i j) = fun u => ∫ y, pd u y * (sc u y i * sc u y j) from funext e]
  exact h2.measurable

/-! ## `thm:main1`(c), the one-step estimator and the bound -/

/-- **The estimator with local errors `Tₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` is efficient at `(ϑ₀,η)`**: measurable,
`Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`, and along every subsequence with `Γₙ(η) → Γ ≻ 0` regular (under every local
alternative) with limit `N(0,Γ⁻¹)`. -/
def EffAt_56p {m : ℕ → ℕ} {q : ℕ} {N : Type*} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ) (η : N) : Prop :=
  (∀ n, Measurable (T n)) ∧ ExpandsUnder X T η η ∧
    ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
      AsymptoticStats.AttainsBound (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
        (fun v k => X.P (φ k) v.ofLp η) (fun k ω => WithLp.toLp 2 (T (φ k) ω)) Γ

/-- **The conclusions of `thm:main1`(b) for the one-step estimator, with the smoothness unknown** (centred
coordinates), for the experiment `X` of the data, at every nuisance value in `H'`:
1. at the truth: eigenvalues of `Γₙ` in `[c,C]`, LAN, exact moments and CLT of the score;
2. at every `η`: LAN, `Γₙ(η) − Γₙ → 0`, `Zₙ(η) − Zₙ → 0`, mutual contiguity with the truth;
3. at every `η`: no estimator does better: the local asymptotic minimax bound; the convolution theorem for every
   regular estimator; subsequences with `Γₙ(η) → Γ ≻ 0` exist;
4. at every `η*`: `sup_{|u|≤T}|ΔₙIₙ(ϑ₀+Δₙu,η*)Δₙ − Γₙ| → 0`;
5. **the one-step estimator** with the nuisance fixed at any `η*`, from any (measurable) pilot with
   `Δₙ⁻¹(ϑ̃−ϑ₀) = O_P(1)` and any (measurable) `Î` with `Δₙ(Î − Iₙ(ϑ̃,η*))Δₙ → 0`, under **every** `P_{ϑ₀,η}`:
   it is measurable, `Δₙ⁻¹(ϑ̂−ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)`, and along every subsequence with `Γₙ(η) → Γ ≻ 0` it is
   regular with limit `N(0,Γ⁻¹)`: it attains the bound;
6. the same with `Î = Iₙ(ϑ̃,η*)`, the exact information, as in `thm:efficiency`(b). -/
structure Main1c_56p {m : ℕ → ℕ} {q : ℕ} {N : Type*} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (H' : Set N) : Prop where
  prob : ∀ n u η, IsProbabilityMeasure (X.P n u η)
  eig : EigBdd (fun n => X.Γ n X.η₀)
  lan0 : LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X
  nuis : ∀ η ∈ H', LANAt X η ∧ (∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) ∧
    ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) ∧ MutContig (Pb X X.η₀) (Pb X η)
  minimax : ∀ η ∈ H', LamMinimaxAt X η
  conv : ∀ η ∈ H', Shared56b.ConvSub_56b X η
  subseq : ∀ η ∈ H', ∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
    Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) ∧ Γ.PosDef
  infoUnif : ∀ ηs ∈ H', X.InfoUnif ηs
  onestep : ∀ ηs ∈ H', ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, (∀ n, Measurable (T n)) →
    BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
    ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
    (∀ n i j, Measurable fun ω => Ihat n ω i j) →
    (∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j)) →
    ∀ η ∈ H', EffAt_56p X (oneStepEst X.sc Ihat T ηs) η
  onestepExact : ∀ ηs ∈ H', ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, (∀ n, Measurable (T n)) →
    BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
    ∀ η ∈ H', EffAt_56p X (oneStepEst X.sc (fun n ω => X.I n (T n ω) ηs) T ηs) η

/-- **`thm:main1`(c), one-step part, on any design** (`NlBetaFamily` form): under `ass:ellip`, `ass:score`(a) and
`ass:info` with the smoothness unknown. -/
theorem main1c_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hI : P.InfoAss_56p γ Kd x hx) :
    Main1c_56p (P.covC_56p Kd x hx).toExper H' := by
  obtain ⟨hEig, h0, hN, hRep⟩ := P.conds_56p h hd Kd x hx hK1 hK hDb hxD hI
  set Cc := P.covC_56p Kd x hx
  have hX : IsCovExper Cc.toExper Cc := Cc.isCovExper_toExper
  have hdv : Cc.IsDeriv := P.isDeriv_p1CovC _ Kd x _ hx
  have hH := fun η => hypC_trivRep (d := 0) (X := Cc.toExper) hEig η
  have hS : ∀ n η, Continuous fun u => Cc.Sig n u η := fun n η => P.continuous_Sig_56p _ Kd x _ n η
  have hη0 : Cc.toExper.η₀ = P.η0 := rfl
  have one : ∀ ηs ∈ H', Cc.toExper.InfoUnif ηs ∧
      ∀ T : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → Fin q → ℝ, BddP (Pb Cc.toExper Cc.toExper.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → Matrix (Fin q) (Fin q) ℝ,
      (∀ i j, ConvP (Pb Cc.toExper Cc.toExper.η₀) (fun n ω => Ihat n ω i j - Cc.toExper.I n (T n ω) ηs i j)) →
      ∀ η ∈ H', ExpandsUnder Cc.toExper (oneStepEst Cc.toExper.sc Ihat T ηs) η η ∧
        AttainsAt Cc.toExper (oneStepEst Cc.toExper.sc Ihat T ηs) η := by
    intro ηs hηs
    obtain ⟨R, V, rfl, hW, hL, hR, hC2⟩ := hRep ηs hηs
    obtain ⟨h1, h2⟩ := onestep_L4_56p hX hdv hW hL hR hC2 h0 (hN _ h.η0_mem) (hN _ hηs) hEig
    exact ⟨h1, fun T hT Ihat hadm η hη => h2 hT hadm (hN η hη)⟩
  have os : ∀ ηs ∈ H', ∀ T : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → Fin q → ℝ, (∀ n, Measurable (T n)) →
      BddP (Pb Cc.toExper Cc.toExper.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → Matrix (Fin q) (Fin q) ℝ,
      (∀ n i j, Measurable fun ω => Ihat n ω i j) →
      (∀ i j, ConvP (Pb Cc.toExper Cc.toExper.η₀) (fun n ω => Ihat n ω i j - Cc.toExper.I n (T n ω) ηs i j)) →
      ∀ η ∈ H', EffAt_56p Cc.toExper (oneStepEst Cc.toExper.sc Ihat T ηs) η := by
    intro ηs hηs T hTm hT Ihat hIm hadm η hη
    have hm : ∀ n, Measurable (oneStepEst Cc.toExper.sc Ihat T ηs n) :=
      measurable_oneStepEst_of_cov hX (fun n => hS n ηs) hTm hIm
    obtain ⟨e1, e2⟩ := (one ηs hηs).2 T hT Ihat hadm η hη
    exact ⟨hm, e1, fun hP φ Γ hφ hΓ hpd => e2 hP (fun n => (hm n).aemeasurable) φ Γ hφ hΓ hpd⟩
  have hc1 : ∀ η ∈ H', ∀ i j, Tendsto (fun n => Cc.toExper.Γ n η i j - Cc.toExper.Γ n Cc.toExper.η₀ i j) atTop (𝓝 0) :=
    fun η hη => c1_of_cov_eigen hX h0 (hN η hη) _ (hH η)
  exact
    { prob := fun n u η => hX.isProbabilityMeasure_all n u η
      eig := hEig
      lan0 := partA_of_cov hX h0
      nuis := fun η hη => ⟨(c4_of_cov_eigen hX (hN η hη) _ (hH η)).1, hc1 η hη,
        c2_of_cov_eigen hX (hN η hη) _ (hH η), c3_of_cov_eigen hX (hN η hη)⟩
      minimax := fun η hη => lamMinimaxAt_of_nuisCondEigen hX (hN η hη)
      conv := fun η hη => Rv56L.convSub_of_nuisCondEigen hX (hN η hη)
      subseq := fun η hη => exists_subseq_posDef_of_eigBdd_near
        (fun n => (CovData.info_posSemidef _ n _).isHermitian) hEig (hc1 η hη)
      infoUnif := fun ηs hηs => (one ηs hηs).1
      onestep := os
      onestepExact := fun ηs hηs T hTm hT η hη => os ηs hηs T hTm hT _
        (fun n i j => (measurable_infoField_56p Cc (hS n ηs) i j).comp (hTm n))
        (fun i j ε hε => tendsto_const_nhds.congr fun n => Eq.symm (measure_mono_null (t := ∅) (fun ω hω => by
          have h' : ε ≤ |Cc.toExper.I n (T n ω) ηs i j - Cc.toExper.I n (T n ω) ηs i j| := hω
          rw [sub_self, abs_zero] at h'
          exact absurd h' (not_le.2 hε)) measure_empty)) η hη }

/-- **The laws of the experiment are those of the data**: for every `u`, for large `n`, the parameter
`ϑ₀ + Δₙu` (centred coordinates; `uncentre` gives the raw one) lies in `U`, so `P_{u,η}` only involves the family on
`U × H'`. -/
theorem param_mem_56p (h : P.ScoreAss_56p U H' γ γ' C D2ℓ) (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    (hI : P.InfoAss_56p γ Kd x hx) (T : ℝ) : ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      uncentre P.iτ P.iβ P.β0 (Real.log (Kd n) / d) (P.ϑ0 + fun a =>
        P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n a * u a) ∈ U := by
  set L : ℕ → ℝ := fun n => Real.log (Kd n) / d
  obtain ⟨⟨c, hc, Hinfo⟩, -, -⟩ := hI
  obtain ⟨-, hΔ0, -, hβA⟩ := P.norming_56p hd L Kd x hx γ (fun b => ⟨h.γ_nonneg b, h.γ_le b⟩) hK hc Hinfo
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 h.U_nhds
  have hβL : Tendsto (fun n => P.ΔP L Kd x hx n P.iβ * L n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (by simp only [ΔP]; positivity) ?_) (fun n => ?_) (hβA (1 / d))
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hK1 n)) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by simp only [L]; rw [one_div, inv_mul_eq_div]; linarith)
        (by simp only [ΔP]; positivity)
  filter_upwards [P.cptN_near L (P.ΔP L Kd x hx) hΔ0 hβL T ρ hρ] with n hn u hu
  rw [← P.cptN_eq_uncentre L (P.ΔP L Kd x hx) n u]
  exact hρU (hn u hu)

/-- `Σₙ(u,η)` is the covariance matrix of the data under the density `f_{ϑ,η} = e^{ℓ(ϑ,η)}` at the raw parameter `ϑ`
whose centred coordinates are `ϑ₀ + Δₙu`. -/
theorem Sig_eq_56p (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (u : Fin q → ℝ) (η : P2Vec r) : (P.covC_56p Kd x hx).Sig n u η = specCov volume (x n) (fun ω => Real.exp (P.ℓ
      (uncentre P.iτ P.iβ P.β0 (Real.log (Kd n) / d) (P.ϑ0 + fun a =>
        P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n a * u a)) η ω)) := by
  rw [← P.cptN_eq_uncentre (fun n => Real.log (Kd n) / d) (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx) n u]
  rfl

/-- **`ass:info` from the conclusions of `prop:quorders`** (as `cor_verify_d_paper_unknown` gives them on quasi-uniform
separated designs). -/
theorem infoAss_of_quorders_56p (γ : Fin q → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    (h1 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n a a) ∧
      ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n a a)) *
        P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n *
        diagonal (fun a => 1 / √(P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n a a))) u)
    (h2 : ∃ Cm : ℝ, ∀ n, 1 ≤ Kd n → ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
      ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) ≤
        ENNReal.ofReal (Cm * Kd n))
    {cs A : ℝ} (hcs : 0 < cs) (h3 : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-A) ≤ dist (x n j) (x n k)) :
    P.InfoAss_56p γ Kd x hx where
  info := h1
  moment := by
    obtain ⟨Cm, hCm⟩ := h2
    exact ⟨Cm, Eventually.of_forall fun n => (P.lintegral_μT_le_christ (fun _ => 0) Kd x (fun _ _ => 0) hx n _).trans
      (hCm n (hK1 n))⟩
  sep := by
    refine ⟨A + 1, ?_⟩
    filter_upwards [hK.eventually_ge_atTop (1 / cs)] with n hn j k hjk
    have hKp : (0 : ℝ) < Kd n := by exact_mod_cast hK1 n
    refine le_trans ?_ (h3 n j k hjk)
    rw [neg_add, Real.rpow_add hKp, Real.rpow_neg_one, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_le_comm₀ hKp hcs, ← one_div]; exact hn

/-- `Γₙ = ΔₙIₙΔₙ` at the truth. -/
theorem info_cov_56p (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    (P.covC_56p Kd x hx).info n P.η0 = diagonal (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n) *
      P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n * diagonal (P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n) :=
  P.info_scale _ Kd x hx _ n

end NlBetaFamily
end MLEJets.NlBeta

namespace MLEJets.NlBeta

/-! ## The paper's local family -/

namespace NlBetaLocal

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal

variable {d q r : ℕ}

/-- `ass:score`(a) for the family given on `Θ' × H'` only (clauses of `NlBetaFamily.ScoreAss_56p`), on a neighbourhood
`U ⊆ Θ'` of `ϑ₀`. -/
structure ScoreAss_56p (Lf : NlBetaLocal q r d) (U : Set (Fin q → ℝ)) (γ : Fin q → ℝ) (γ' C : ℝ)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) : Prop where
  U_nhds : U ∈ 𝓝 Lf.ϑ0
  H'_open : IsOpen Lf.H'
  H'_convex : Convex ℝ Lf.H'
  γ_nonneg : ∀ j, 0 ≤ γ j
  γ_le : ∀ j, 2 * γ j ≤ d
  γ'_gt : (d : ℝ) < 2 * γ'
  Fβ : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ ω, |Lf.Dℓ θ η ω (Pi.single Lf.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C
  Fj : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ j, j ≠ Lf.iτ → j ≠ Lf.iβ → ∀ ω, |Lf.Dℓ θ η ω (Pi.single j 1)| ≤ C * wP (γ j) ω
  D2 : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ ω a, HasFDerivAt (fun t => Lf.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ
  D2cont : ∀ η ∈ Lf.H', ∀ ω a, ContinuousOn (fun θ => D2ℓ θ η ω a) U
  F2jk : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ ω j k, j ≠ Lf.iτ → j ≠ Lf.iβ → k ≠ Lf.iτ → k ≠ Lf.iβ →
    |D2ℓ θ η ω j (Pi.single k 1)| ≤ C * (wP (γ j) ω * wP (γ k) ω)
  F2jβ : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ ω j, j ≠ Lf.iτ → j ≠ Lf.iβ →
    |D2ℓ θ η ω j (Pi.single Lf.iβ 1)| ≤ C * wP (γ j) ω ∧ |D2ℓ θ η ω Lf.iβ (Pi.single j 1)| ≤ C * wP (γ j) ω
  F2ββ : ∀ θ ∈ U, ∀ η ∈ Lf.H', ∀ ω, |D2ℓ θ η ω Lf.iβ (Pi.single Lf.iβ 1)| ≤ C
  nuis : ∀ η ∈ Lf.H', ∀ ω, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivAt (fun e => Lf.ℓ Lf.ϑ0 e ω) G η ∧ ‖G‖ ≤ C * wP γ' ω
  nuisMixed : ∀ η ∈ Lf.H', ∀ ω a, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivAt (fun e => Lf.Dℓ Lf.ϑ0 e ω (Pi.single a 1)) G η ∧
      ‖G‖ ≤ C * ((if a = Lf.iτ ∨ a = Lf.iβ then 1 else wP (γ a) ω) * wP γ' ω)

/-- The Fisher information about `ϑ^c` at the truth, trace formula: `½tr(Σ⁻¹Σ[s_af₀]Σ⁻¹Σ[s_bf₀])` with the centred
scores `s_a + 2Lsc·1_{a=β}`, `Lsc = (log K)/d`. -/
def infoMat_56p (Lf : NlBetaLocal q r d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  let S : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ := specCov volume (x n) fun ω => Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω)
  let dS : Fin q → Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ := fun a => specCov volume (x n) fun ω =>
    (Lf.Dℓ Lf.ϑ0 Lf.η0 ω (Pi.single a 1) + if a = Lf.iβ then 2 * (Real.log (Kd n) / d) else 0) *
      Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω)
  Matrix.of fun a b => (S⁻¹ * dS a * S⁻¹ * dS b).trace / 2

/-- **`ass:info`, smoothness unknown**, on the paper's family. -/
structure InfoAss_56p (Lf : NlBetaLocal q r d) (γ : Fin q → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) : Prop where
  diag : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, c * ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
    (if a = Lf.iτ then 1 else if a = Lf.iβ then MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω else wP (γ a) ω) ^ 2 ≤
      Lf.infoMat_56p Kd x n a a
  eig : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤
    quad (diagonal (fun a => 1 / √(Lf.infoMat_56p Kd x n a a)) * Lf.infoMat_56p Kd x n *
      diagonal (fun a => 1 / √(Lf.infoMat_56p Kd x n a a))) u
  moment : ∃ Cm : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
    ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume (x n)
      (fun ω => Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω)) ω)) ≤ ENNReal.ofReal (Cm * Kd n)
  sep : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-A) ≤ dist (x n j) (x n k)

/-- The raw parameter whose centred coordinates are `ϑ₀ + Δₙu`, `Δₙ = diag(Iₙ)^{-1/2}`, `Lsc = (log K)/d`. -/
def param_56p (Lf : NlBetaLocal q r d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (u : Fin q → ℝ) : Fin q → ℝ :=
  uncentre Lf.iτ Lf.iβ Lf.β0 (Real.log (Kd n) / d)
    (Lf.ϑ0 + fun a => 1 / √(Lf.infoMat_56p Kd x n a a) * u a)

set_option maxHeartbeats 800000 in
/-- **`thm:main1`(c), one-step part: efficiency on any design with the smoothness unknown.** The paper's family on
`Θ' × H'` (`NlBetaLocal`: `ass:ellip`, local domination), `ass:score`(a), `ass:info`; any design of distinct points in a
bounded set. There is a Gaussian experiment `X` of the data whose laws are, for every bounded set of local parameters and
all large `n`, `N(0,Σ[f_{ϑ,η}])` at the raw parameter `ϑ` with centred coordinates `ϑ₀ + Δₙu`, for every `η ∈ H'`, with
`Γₙ = ΔₙIₙΔₙ` at the truth, and `Main1c_56p X H'` holds. -/
theorem thm_main1c_paper_56p (Lf : NlBetaLocal q r d) {U : Set (Fin q → ℝ)} {γ : Fin q → ℝ} {γ' C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : Lf.ScoreAss_56p U γ γ' C D2ℓ) (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → EuclideanSpace ℝ (Fin d))
    (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ Kd n) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hI : Lf.InfoAss_56p γ Kd x) :
    ∃ Cv : CovData Kd q (P2Vec r), Cv.η₀ = Lf.η0 ∧ Cv.IsDeriv ∧
      (∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → Lf.param_56p Kd x n u ∈ U ∧ ∀ η ∈ Lf.H',
        Cv.Sig n u η = specCov volume (x n) fun ω => Real.exp (Lf.ℓ (Lf.param_56p Kd x n u) η ω)) ∧
      (∀ n, Cv.info n Lf.η0 = diagonal (fun a => 1 / √(Lf.infoMat_56p Kd x n a a)) * Lf.infoMat_56p Kd x n *
        diagonal (fun a => 1 / √(Lf.infoMat_56p Kd x n a a))) ∧
      NlBetaFamily.Main1c_56p Cv.toExper Lf.H' := by
  obtain ⟨P, δ, hδ, e1, e2, e3, e4, e5, hag⟩ := Lf.exists_extend (Θc := {Lf.ϑ0}) isCompact_singleton
    (singleton_subset_iff.2 Lf.ϑ0_mem) rfl
  have hagB : ∀ θ ∈ ball Lf.ϑ0 δ, ∀ η ∈ Lf.H', ∀ ω, P.ℓ θ η ω = Lf.ℓ θ η ω ∧ P.Dℓ θ η ω = Lf.Dℓ θ η ω :=
    fun θ hθ => hag θ ⟨Lf.ϑ0, rfl, mem_ball_iff_norm.1 hθ⟩
  have h0b : Lf.ϑ0 ∈ ball Lf.ϑ0 δ := mem_ball_self hδ
  have hℓ0 : ∀ ω, P.ℓ P.ϑ0 P.η0 ω = Lf.ℓ Lf.ϑ0 Lf.η0 ω := fun ω => by rw [e1, e2]; exact (hagB _ h0b _ Lf.η0_mem ω).1
  have hD0 : ∀ ω, P.Dℓ P.ϑ0 P.η0 ω = Lf.Dℓ Lf.ϑ0 Lf.η0 ω := fun ω => by rw [e1, e2]; exact (hagB _ h0b _ Lf.η0_mem ω).2
  have hS : P.ScoreAss_56p (U ∩ ball Lf.ϑ0 δ) Lf.H' γ γ' C D2ℓ :=
    { U_nhds := by rw [e1]; exact inter_mem h.U_nhds (ball_mem_nhds _ hδ)
      H'_open := h.H'_open
      H'_convex := h.H'_convex
      η0_mem := by rw [e2]; exact Lf.η0_mem
      γ_nonneg := h.γ_nonneg
      γ_le := h.γ_le
      γ'_gt := h.γ'_gt
      Fβ := fun θ hθ η hη ω => by rw [(hagB θ hθ.2 η hη ω).2, e4]; exact h.Fβ θ hθ.1 η hη ω
      Fj := fun θ hθ η hη j h1 h2 ω => by
        rw [(hagB θ hθ.2 η hη ω).2]; exact h.Fj θ hθ.1 η hη j (e3 ▸ h1) (e4 ▸ h2) ω
      D2 := fun θ hθ η hη ω a => (h.D2 θ hθ.1 η hη ω a).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hθ.2] with t ht; rw [(hagB t ht η hη ω).2])
      D2cont := fun η hη ω a => (h.D2cont η hη ω a).mono inter_subset_left
      F2jk := fun θ hθ η hη ω j k h1 h2 h3 h4 => h.F2jk θ hθ.1 η hη ω j k (e3 ▸ h1) (e4 ▸ h2) (e3 ▸ h3) (e4 ▸ h4)
      F2jβ := fun θ hθ η hη ω j h1 h2 => by rw [e4]; exact h.F2jβ θ hθ.1 η hη ω j (e3 ▸ h1) (e4 ▸ h2)
      F2ββ := fun θ hθ η hη ω => by rw [e4]; exact h.F2ββ θ hθ.1 η hη ω
      nuis := fun η hη ω => by
        obtain ⟨G, hG, hb⟩ := h.nuis η hη ω
        refine ⟨G, hG.congr_of_eventuallyEq ?_, hb⟩
        filter_upwards [h.H'_open.mem_nhds hη] with e he
        rw [e1]; exact (hagB _ h0b e he ω).1
      nuisMixed := fun η hη ω a => by
        obtain ⟨G, hG, hb⟩ := h.nuisMixed η hη ω a
        refine ⟨G, hG.congr_of_eventuallyEq ?_, by rw [e3, e4]; exact hb⟩
        filter_upwards [h.H'_open.mem_nhds hη] with e he
        rw [e1, (hagB _ h0b e he ω).2] }
  -- the information
  have hf0 : P.f0 = fun ω => Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω) := funext fun ω => by
    show Real.exp (P.ℓ P.ϑ0 P.η0 ω) = _; rw [hℓ0]
  have hIe : ∀ n, P.Iβ (fun n => Real.log (Kd n) / d) Kd x hx n = Lf.infoMat_56p Kd x n := fun n => by
    have hdS : ∀ a, (P.p1CovC (fun n => Real.log (Kd n) / d) Kd x (fun _ _ => 1)).dSigE
        (P.DrC (fun n => Real.log (Kd n) / d) (fun _ _ => 1)) n P.η0 a = specCov volume (x n) (fun ω =>
        (Lf.Dℓ Lf.ϑ0 Lf.η0 ω (Pi.single a 1) + if a = Lf.iβ then 2 * (Real.log (Kd n) / d) else 0) *
          Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω)) := fun a => by
      unfold P1CovData.dSigE
      congr 1; funext ω
      rw [P.DrC_single_eta, P.cptN_zero, hD0, e4]
      show Real.exp (P.ℓ P.ϑ0 P.η0 ω) / Real.exp (P.ℓ P.ϑ0 P.η0 ω) * _ * Real.exp (P.ℓ P.ϑ0 P.η0 ω) = _
      rw [div_self (Real.exp_pos _).ne', hℓ0]; ring
    have hS0 : (P.p1CovC (fun n => Real.log (Kd n) / d) Kd x (fun _ _ => 1)).Sig n 0 P.η0 =
        specCov volume (x n) (fun ω => Real.exp (Lf.ℓ Lf.ϑ0 Lf.η0 ω)) := by
      unfold P1CovData.Sig
      congr 1; funext ω
      show Real.exp (P.ℓ (P.cptN _ _ n 0) P.η0 ω) = _
      rw [P.cptN_zero, hℓ0]
    ext a b
    simp only [NlBetaFamily.Iβ, infoMat_56p, CovData.info, P1CovData.toCovData, of_apply]
    rw [hS0, hdS a, hdS b]
    congr!
  have hΔe : P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx = fun n a => 1 / √(Lf.infoMat_56p Kd x n a a) := by
    funext n a; simp only [NlBetaFamily.ΔP]; rw [hIe]
  have hIP : P.InfoAss_56p γ Kd x hx :=
    { info := by
        obtain ⟨c1, hc1, h1⟩ := hI.diag
        obtain ⟨c2, hc2, h2⟩ := hI.eig
        refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
        filter_upwards [h1, h2] with n hn1 hn2
        rw [hIe, hΔe]
        refine ⟨fun a => le_trans ?_ (hn1 a), fun u => le_trans ?_ (hn2 u)⟩
        · unfold NlBetaFamily.menvβ NlBetaFamily.mfun
          rw [e3, e4]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg fun ω => sq_nonneg _)
        · refine mul_le_mul_of_nonneg_right (min_le_right _ _) ?_
          simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      moment := by rw [hf0]; exact hI.moment
      sep := hI.sep }
  have hpar : ∀ n u, uncentre P.iτ P.iβ P.β0 (Real.log (Kd n) / d) (P.ϑ0 + fun a =>
      P.ΔP (fun n => Real.log (Kd n) / d) Kd x hx n a * u a) = Lf.param_56p Kd x n u := fun n u => by
    rw [hΔe, e1, e3, e4, e5]; rfl
  refine ⟨P.covC_56p Kd x hx, e2, P.isDeriv_p1CovC _ Kd x _ hx, fun T => ?_, fun n => ?_,
    P.main1c_56p hS hd Kd x hx hK1 hK hDb hxD hIP⟩
  · filter_upwards [P.param_mem_56p hS hd Kd x hx hK1 hK hIP T] with n hn u hu
    have hm := hn u hu
    rw [hpar] at hm
    refine ⟨hm.1, fun η hη => ?_⟩
    have e : (fun ω => Real.exp (P.ℓ (Lf.param_56p Kd x n u) η ω)) =
        fun ω => Real.exp (Lf.ℓ (Lf.param_56p Kd x n u) η ω) :=
      funext fun ω => congrArg Real.exp (hagB _ hm.2 η hη ω).1
    have e' := P.Sig_eq_56p Kd x hx n u η
    rw [hpar] at e'
    exact e'.trans (congrArg (specCov volume (x n)) e)
  · have t := P.info_cov_56p Kd x hx n
    rw [hIe, hΔe] at t
    rw [← e2]; exact t

end NlBetaLocal
end MLEJets.NlBeta


/-! ## The hypotheses hold on an example: `d = 1`, `f = e^τ(1+ω²)^{-β}` near `β₀ = 1`, points `j/n` -/

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower
open GaussianLean.Skeleton

theorem w2_score_56p : w2fam.ScoreAss_56p Θcw Set.univ (fun _ => 0) 1 0 (fun _ _ _ _ => 0) where
  U_nhds := ball_mem_nhds _ (by norm_num)
  H'_open := isOpen_univ
  H'_convex := convex_univ
  η0_mem := mem_univ _
  γ_nonneg _ := le_rfl
  γ_le _ := by norm_num
  γ'_gt := by norm_num
  Fβ θ hθ η _ ω := by
    have h1 := b2'_near (Θcw_beta hθ)
    show |w2Dℓ θ η ω (Pi.single 1 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ 0
    rw [w2Dℓ_apply, h1]; simp
  Fj θ _ η _ j h0 h1 := (w2_vac h0 h1).elim
  D2 θ hθ η _ ω a := w2_QuNearF2.D2 θ hθ η (Subsingleton.elim _ _) ω a
  D2cont _ _ _ _ := continuousOn_const
  F2jk θ _ η _ ω j k h0 h1 := (w2_vac h0 h1).elim
  F2jβ θ _ η _ ω j h0 h1 := (w2_vac h0 h1).elim
  F2ββ θ _ η _ ω := by simp
  nuis η _ ω := ⟨0, hasFDerivAt_const _ _, by simp⟩
  nuisMixed η _ ω a := ⟨0, hasFDerivAt_const _ _, by simp⟩

/-- **`main1c_56p` applies**: every hypothesis is discharged. -/
theorem main1c_witness_56p : NlBetaFamily.Main1c_56p
    (w2fam.covC_56p (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))).toExper
    Set.univ := by
  obtain ⟨-, h1, Cm, h2⟩ := w2fam.cor_verify_d_paper_unknown le_rfl
    (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1) (fun n => cubePt 1 (n + 1))
    (fun n => cubePt_injective one_pos (n + 1)) (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4)
    w2_hLd w2_hLb (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩) w2_hsdiff (Ce := 0)
    (fun b h0 h1 => (w2_vac h0 h1).elim) (Cg := 4) (fun b h0 h1 => (w2_vac h0 h1).elim) w2_hβgrad w2_hgr w2_hbl
    (unitCube_bounded (d := 1)) (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
    (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
    (fun n j k hjk => cubePt1_sep n j k hjk) w_hL
  exact w2fam.main1c_56p w2_score_56p le_rfl (fun n => n + 1) (fun n => cubePt 1 (n + 1))
    (fun n => cubePt_injective one_pos (n + 1)) (fun n => Nat.le_add_left 1 n) w_hK (unitCube_bounded (d := 1))
    (fun n j => cubePt_mem j)
    (w2fam.infoAss_of_quorders_56p (fun _ => 0) (fun n => n + 1) (fun n => cubePt 1 (n + 1))
      (fun n => cubePt_injective one_pos (n + 1)) (fun n => Nat.le_add_left 1 n) w_hK h1
      ⟨Cm, fun n hn => (h2 n hn).1⟩ (by norm_num : (0 : ℝ) < 1) (fun n j k hjk => cubePt1_sep n j k hjk))

end MLEJets.NlBeta.Witness

