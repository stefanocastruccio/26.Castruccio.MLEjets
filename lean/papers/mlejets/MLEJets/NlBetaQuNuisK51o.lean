import MLEJets.Bridge.P1NuisKMat51o
import MLEJets.NlBetaQuNuisDm51o
import MLEJets.Bridge.P1PropQumle51oK

/-!
# The mean shift of the pointwise nuisance remainder for the noiseless data

For fixed `u` and `η ∈ H₁`, `Kₙ(u,η) = 𝒦ₙ(u,η) − 𝒦ₙ(0,η) − 𝒦ₙ(u,η₀) + 𝒦ₙ(0,η₀) → 0` for the
representation `repQ` (`abs_klPart_mixed_le` with the frequency split of supp/tool_lik.tex l.273-274):

* `band_split`: the band part `|ω| ≤ A` of a bounded symbol has trace norm `≤ C₀ K_b vol(B_A)` (`(F3)`, `D_n ≤ C₀`);
* `hs2_Emat_u_le`: `‖E(u,η₀)‖²_HS ≤ ‖u‖² Q_M` (the envelopes of (E), (F4));
* the band contribution is killed by `‖E(u,η₀)‖ → 0` (`norm_Emat_incr_tendsto`), the tail by the decay
  `|r_{0,η}| ≤ e^K K w_{γ'}`, `2γ' > d` (`QuNuisSB`), the mixed increment by `hs2_mixed_tendsto`.

* **`lkNuisRemPtK_repQ`**: `LkNuisRemPtK` for `repQ` (paper rates and hypotheses);
* **`prop_qumle_paper_51o_gen_Lip`**: `prop:qumle` (both claims) over `Θ × H₁`, any closed `H₁ ⊆ H`, with the
  stochastic Lipschitz bound `LkNuisRemLip` the only named input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1CovData

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*} {d : ℕ} {C : P1CovData q N d}

/-- **Band/tail split of a bounded symbol**: the band part `1_{|ω| ≤ A} g` has trace norm `≤ C₀ K_b vol(B_A)`, and
the remainder is the compression of the tail symbol `1_{|ω| > A} g`. -/
theorem band_split (Wh : C.Whitening) (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) {Kb C₀ A : ℝ}
    (hKb : 0 ≤ Kb) (hgb : ∀ ω, |g ω| ≤ Kb) (hC₀ : 0 ≤ C₀) (hgD : ∀ ω, C.gD n ω ≤ C₀) :
    (∀ Y, |(l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
        (fun p => (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A).indicator g p.1) * Y).trace| ≤
        (C₀ * Kb * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A)).toReal) * ‖Y‖) ∧
    l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) -
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
          (fun p => (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A).indicator g p.1) =
      l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
        (fun p => (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A)ᶜ.indicator g p.1) := by
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A with hBdef
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => gramDens_nonneg Wh n ω
  have hφ := (C.l2Rep Wh 0 0 0).ortho n
  have hbm : Measurable (B.indicator g) := hgm.indicator hBm
  have hcm : Measurable (Bᶜ.indicator g) := hgm.indicator hBm.compl
  have hvol : volume B < ⊤ := measure_closedBall_lt_top
  have hInd : Integrable (B.indicator (fun _ => Kb * C₀)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrableOn_const hvol.ne).integrable_indicator hBm
  have hgi : ∀ (s : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet s →
      Integrable (fun ω => |s.indicator g ω| * C.gD n ω) := fun s hs => by
    refine ((C.integrable_gD n).const_mul Kb).mono' ((hgm.indicator hs).abs.mul (C.measurable_gD n)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hgD0 ω))]
    refine mul_le_mul_of_nonneg_right ?_ (hgD0 ω)
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω]; exact hgb ω
    · rw [indicator_of_notMem hω, abs_zero]; exact hKb
  refine ⟨?_, ?_⟩
  · -- trace-norm bound for the band part
    have hbB : BddSymb (csMeas volume) (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => B.indicator g p.1) Kb :=
      ⟨(hbm.comp measurable_fst).aestronglyMeasurable, ae_of_all _ fun p => by
        by_cases hp : p.1 ∈ B
        · rw [indicator_of_mem hp]; exact hgb _
        · rw [indicator_of_notMem hp, abs_zero]; exact hKb⟩
    have hpt : ∀ ω, |B.indicator g ω| * C.gD n ω ≤ B.indicator (fun _ => Kb * C₀) ω := fun ω => by
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω, indicator_of_mem hω]
        exact mul_le_mul (hgb ω) (hgD ω) (hgD0 ω) hKb
      · rw [indicator_of_notMem hω, indicator_of_notMem hω, abs_zero, zero_mul]
    have hbi : Integrable (fun ω => |B.indicator g ω| * C.gD n ω) := hgi B hBm
    intro Y
    refine (MLEJets.Bridge.abs_trace_l2Mat_mul_le hφ hbB Y).trans ?_
    rw [mul_comm _ ‖Y‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hI := integral_fst_mul_chrW Wh n (h := fun ω => |B.indicator g ω|) hbm.abs.aestronglyMeasurable hbi
    refine (le_of_eq hI).trans ?_
    calc ∫ ω, |B.indicator g ω| * C.gD n ω ≤ ∫ ω, B.indicator (fun _ => Kb * C₀) ω :=
          integral_mono hbi hInd hpt
      _ = C₀ * Kb * (volume B).toReal := by
          rw [integral_indicator_const _ hBm, smul_eq_mul, Measure.real]; ring
  · -- linearity
    have h := l2Mat_add_fst Wh n hbm hcm (hgi B hBm) (hgi Bᶜ hBm.compl)
    have e : (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => B.indicator g p.1 + Bᶜ.indicator g p.1) =
        fun p => g p.1 := funext fun p => indicator_self_add_compl_apply B g p.1
    rw [e] at h
    rw [h]; abel

lemma klPart_zero' {k : ℕ} : klPart (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [klPart]

/-- `Kₙ(u,η) = 𝒦(E_a) − 𝒦(E_b) − 𝒦(E_c)` in whitened `L²` coordinates (`E(0,η₀) = 0`). -/
lemma nuisK_eq [NormedAddCommGroup N] [NormedSpace ℝ N] (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (Wh : C.Whitening) (n : ℕ)
    (u : Fin q → ℝ) (η : N) :
    nuisK (C.toCovData hx hpos DrE) n u η =
      klPart (Emat Wh n u η) - klPart (Emat Wh n 0 η) - klPart (Emat Wh n u C.η0) := by
  set CD := C.toCovData hx hpos DrE
  have hW := l2Rep_whitens (C := C) (Wh := Wh) 0 0 0
  have hk : ∀ v ξ, CD.klM n v ξ = klPart (Emat Wh n v ξ) := fun v ξ => by
    obtain ⟨hQ, e⟩ := CD.Ef_eq_cj_l2 hW rfl n v ξ
    rw [CovData.klM_eq_klPart, e, klPart_cj hQ]
    rfl
  simp only [nuisK, hk]
  have h0 : Emat Wh n 0 CD.η₀ = 0 := Emat_zero_base Wh n
  rw [h0, klPart_zero']
  simp only [CD, toCovData]
  ring

end MLEJets.Bridge.P1CovData

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `|r_{0,η}| ≤ e^K K w_{γ'}` (the nuisance decay at `ϑ₀`). -/
lemma abs_rE_zero_le (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {K γ' : ℝ} (hK : 0 ≤ K) (hγ'0 : 0 ≤ γ')
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (h0 : P.ϑ0 ∈ Θc) {η : P2Vec r} (hη : η ∈ H) (n : ℕ) (ω : E) :
    |(P.p1CovC L Kd x Δ).rE n 0 η ω| ≤ Real.exp K * K * GaussianLean.R1.wP γ' ω := by
  have e : (P.p1CovC L Kd x Δ).rE n 0 η ω = Real.exp (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := by
    have h1 := P.one_add_rE L Kd x Δ n 0 η ω
    rw [P.cptN_zero] at h1
    linarith
  have hd := hdec P.ϑ0 h0 η hη ω
  have hw1 := wP_le_one hγ'0 ω
  have ht : |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ K := hd.trans (mul_le_of_le_one_right hK hw1)
  rw [e]
  refine (abs_exp_sub_one_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.2 ht) hd (abs_nonneg _) (Real.exp_pos _).le

/-- **`LkNuisRemPtK` for `repQ`**: under the hypotheses of `nuisDm_trace_tendsto_repQ`, the mean shift of the
pointwise nuisance remainder tends to `0` (`abs_klPart_mixed_le` with the band/tail split of `E(0,η)`). -/
theorem lkNuisRemPtK_repQ_core [MeasurableSpace (P2Vec r)] (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ)
    (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    {cs : ℝ} (hcs : 0 < cs) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (hΔA : Tendsto (fun n => Δ n P.iβ * Real.log (1 + Atr n)) atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0)) :
    LkNuisRemPtK ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂)
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) := by
  intro U 𝒰 Ha H₁ hA u η hη
  obtain ⟨hP, hF1, h2, -, h4, -, hE, hN1, -, -, hB⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, -, hη0a, -, hH₁, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  have hηa : η ∈ Ha := hH₁ hη
  have hηH : η ∈ H := hB η hηa
  have hη0a' : P.η0 ∈ Ha := hη0a
  have hγ' := hSB.γ'_gt
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ0 : 0 ≤ γ' := by linarith
  have hu𝒰 : ∀ᶠ n in atTop, u ∈ 𝒰 n :=
    (h𝒰b ‖u‖).mono fun n hn => hn (mem_closedBall_zero_iff.2 le_rfl)
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (h𝒰b 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hucal : ∀ᶠ n in atTop, u ∈ P.calU L Δ Θc b n := by
    filter_upwards [hu𝒰, hN1'] with n hn hN'; exact (hN' u hn η hηa).1
  have h0cal : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ P.calU L Δ Θc b n := by
    filter_upwards [h0𝒰, hN1'] with n hn hN'; exact (hN' 0 hn η hηa).1
  have hϑ0 : P.ϑ0 ∈ Θc := by
    obtain ⟨n, hn⟩ := h0cal.exists
    have := hn.1
    rwa [P.cptN_zero] at this
  have hσ := P.cptN_sub_tendsto L Δ hΔ hΔL u
  have hβeq : ∀ n, |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| = |Δ n P.iβ| * |u P.iβ| := fun n => by
    rw [P.cptN_beta, add_sub_cancel_left, abs_mul]
  have hβ0 : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ|) atTop (𝓝 0) := by
    simp only [hβeq]; simpa using (hΔ P.iβ).abs.mul_const |u P.iβ|
  have hβ : Tendsto (fun n => |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| * Real.log (1 + Atr n)) atTop (𝓝 0) := by
    have h := hΔA.abs.mul_const |u P.iβ|
    rw [abs_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hA1] with n hA
    have hl : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    rw [hβeq, abs_mul, abs_of_nonneg hl]; ring
  have hE2 := P.norm_Emat_incr_tendsto hd L Kd x Δ Wh hN hcs hx hK1 hsep b hbbar hpb hs hbn Atr hA1 hrate
    hucal hσ hβ hN.η0mem
  have hz : ∀ n, P1CovData.Emat Wh n 0 P.η0 = 0 := fun n => P1CovData.Emat_zero_base Wh n
  simp only [hz, sub_zero] at hE2
  have hM := P.hs2_mixed_tendsto L Kd x Δ Wh hN hSB hK hdec hDm hdens (hucal.mono fun n hn => hn.1) hσ hβ0 hηH
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hgD0 : ∀ n (ω : E), 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun n ω => P1CovData.gramDens_nonneg Wh n ω
  have hb' : ∀ᶠ n in atTop, b n ≤ (γ' - d / 2) / 4 :=
    (hb0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (γ' - d / 2) / 4))).mono fun n hn => hn.le
  set Cd := C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-(γ' + d / 2)))
  have hHSb : ∀ᶠ n in atTop, hs2 (P1CovData.Emat Wh n 0 η) ≤ Cd := by
    filter_upwards [h0cal, hb'] with n h0n hbn'
    obtain ⟨i2, b2⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ0 hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4)
      (by linarith) (by linarith) hC₀ hgD b hbn' h0n hηH
    have m2 : Measurable fun ω => (P.p1CovC L Kd x Δ).rE n 0 η ω - (P.p1CovC L Kd x Δ).rE n 0 P.η0 ω :=
      ((P.p1CovC L Kd x Δ).measurable_rE n 0 η).sub ((P.p1CovC L Kd x Δ).measurable_rE n 0 P.η0)
    have e : P1CovData.Emat Wh n 0 η = P1CovData.Emat Wh n 0 η - P1CovData.Emat Wh n 0 P.η0 := by
      rw [hz, sub_zero]
    rw [e, P1CovData.Emat_sub_eq]
    exact (P1CovData.hs2_l2Mat_fst_le Wh n m2 i2).trans b2
  -- `‖E(u,η₀)‖²_HS ≤ ‖u‖² Q_M` from (E) and (F4) through the `L²` representation
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
    (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH)) with hRdef
  have hw : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH) n a) :=
    fun n a => P.measurable_MeC _ hw L Δ b _ n a
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) {P.η0} :=
    fun T ε hε => (h2 T ε hε).mono fun n hn v hv ξ hξ a => hn v hv ξ (by rw [mem_singleton_iff.1 hξ]; exact hη0a') a
  have hLM := P1CovData.l2_localM_of_tr Wh hMm h𝒰b hη0a' h2' h4 hE
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  obtain ⟨Qm, hQm0, hQm⟩ := L2Rep.int_sumM_sq_le_of (R := R) hLM.2.1 hR.2.2.1
    (hR.2.2.2.mono fun n hn a => (hn a).1)
  have hEc : ∀ᶠ n in atTop, hs2 (P1CovData.Emat Wh n u P.η0) ≤ ‖u‖ ^ 2 * Qm := by
    filter_upwards [hLM.2.2 ‖u‖, hQm] with n hEn hQn
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht =>
      hEn (t • u) (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2) R.η₀ (mem_singleton _)
    have hpt : ∀ p, R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p ≤
        ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) := fun p => by
      have h1 := R.abs_r_le n u hseg p
      have hc := chrW_nonneg (R.φ n) p
      have h2 : R.r n u R.η₀ p ^ 2 ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc _ ≤ (‖u‖ * ∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p := mul_le_mul_of_nonneg_right h2 hc
        _ = _ := by ring
    have hchr : Integrable (chrW (R.φ n)) (R.ν n) := by
      have := integrable_finsetSum Finset.univ fun i _ => ((R.ortho n).memLp i).integrable_sq
      exact this.congr (Eventually.of_forall fun x => by simp [chrW])
    have hi : Integrable (fun p => R.r n u R.η₀ p ^ 2 * chrW (R.φ n) p) (R.ν n) := by
      refine (hQn.1.const_mul (‖u‖ ^ 2)).mono' (((hR.1 n u).pow 2).mul hchr.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ _))]
      exact hpt p
    have h3 := R.hs2_l2Mat_le_of_sq (hR.1 n u) hi
    calc hs2 (P1CovData.Emat Wh n u P.η0) = hs2 (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := rfl
      _ ≤ _ := h3
      _ ≤ ∫ p, ‖u‖ ^ 2 * ((∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p) ∂R.ν n :=
          integral_mono hi (hQn.1.const_mul _) hpt
      _ = ‖u‖ ^ 2 * ∫ p, (∑ a, R.M n a p) ^ 2 * chrW (R.φ n) p ∂R.ν n := integral_const_mul _ _
      _ ≤ ‖u‖ ^ 2 * Qm := mul_le_mul_of_nonneg_left hQn.2 (sq_nonneg _)
  -- the tail of the nuisance increment
  set Kb := Real.exp K * K with hKbdef
  have hKb : 0 ≤ Kb := by positivity
  have hgb : ∀ n ω, |(P.p1CovC L Kd x Δ).rE n 0 η ω| ≤ Kb := fun n ω =>
    (P.abs_rE_zero_le L Kd x Δ hK hγ0 hdec hϑ0 hηH n ω).trans
      (mul_le_of_le_one_right hKb (wP_le_one hγ0 ω))
  have hfin : ((Module.finrank ℝ E : ℕ) : ℝ) < 2 * γ' := by rw [finrank_euclideanSpace_fin]; linarith
  have hint2 : Integrable (fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ'))) := integrable_one_add_norm hfin
  set tail : ℝ → ℝ := fun A => C₀ * Kb ^ 2 *
    ∫ ω : E, Set.indicator {ω : E | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) ω with htaildef
  have htail : Tendsto tail atTop (𝓝 0) := by
    have := (tendsto_integral_tail_one_add_norm (μ := (volume : Measure E)) hfin).const_mul (C₀ * Kb ^ 2)
    rw [mul_zero] at this
    exact this
  have htail_le : ∀ (A : ℝ) n, hs2 (l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n)
      (Wh.W n)⁻¹) (fun p => (Metric.closedBall (0 : E) A)ᶜ.indicator ((P.p1CovC L Kd x Δ).rE n 0 η) p.1)) ≤
      tail A := fun A n => by
    set g := (P.p1CovC L Kd x Δ).rE n 0 η
    have hcm : Measurable ((Metric.closedBall (0 : E) A)ᶜ.indicator g) :=
      ((P.p1CovC L Kd x Δ).measurable_rE n 0 η).indicator measurableSet_closedBall.compl
    have hmem : ∀ ω : E, ω ∈ (Metric.closedBall (0 : E) A)ᶜ ↔ ω ∈ {ω : E | A < ‖ω‖} := fun ω => by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hpt : ∀ ω, ((Metric.closedBall (0 : E) A)ᶜ.indicator g ω) ^ 2 * (P.p1CovC L Kd x Δ).gD n ω ≤
        C₀ * Kb ^ 2 * Set.indicator {ω : E | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) ω := fun ω => by
      by_cases hω : ω ∈ (Metric.closedBall (0 : E) A)ᶜ
      · rw [indicator_of_mem hω, indicator_of_mem ((hmem ω).1 hω)]
        have h1 := P.abs_rE_zero_le L Kd x Δ hK hγ0 hdec hϑ0 hηH n ω
        have hw0 := wP_nonneg γ' ω
        have h2 : g ω ^ 2 ≤ (Kb * GaussianLean.R1.wP γ' ω) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hwsq : GaussianLean.R1.wP γ' ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
          unfold GaussianLean.R1.wP
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        calc g ω ^ 2 * (P.p1CovC L Kd x Δ).gD n ω ≤ (Kb * GaussianLean.R1.wP γ' ω) ^ 2 * C₀ :=
              mul_le_mul h2 (hgD n ω) (hgD0 n ω) (sq_nonneg _)
          _ = C₀ * Kb ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := by rw [mul_pow, hwsq]; ring
      · rw [indicator_of_notMem hω, indicator_of_notMem (fun h => hω ((hmem ω).2 h))]
        simp
    have hRi : Integrable (fun ω => C₀ * Kb ^ 2 *
        Set.indicator {ω : E | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) ω) :=
      (hint2.indicator (measurableSet_lt measurable_const measurable_norm)).const_mul _
    have hi : Integrable (fun ω => ((Metric.closedBall (0 : E) A)ᶜ.indicator g ω) ^ 2 *
        (P.p1CovC L Kd x Δ).gD n ω) := by
      refine hRi.mono' ((hcm.pow_const 2).mul ((P.p1CovC L Kd x Δ).measurable_gD n)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgD0 n ω))]
      exact hpt ω
    refine (P1CovData.hs2_l2Mat_fst_le Wh n hcm hi).trans ?_
    calc _ ≤ _ := integral_mono hi hRi hpt
      _ = tail A := by rw [integral_const_mul]
  -- the ε-argument
  set c := min c₁ 1 with hcdef
  have hc0 : 0 < c := lt_min hc₁ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  set κ := (1 + 2 / c) ^ 3 with hκdef
  have hκ : 0 < κ := by positivity
  set S := |Cd| + ‖u‖ ^ 2 * Qm + 1 with hSdef
  have hS1 : 1 ≤ S := by have := abs_nonneg Cd; have := mul_nonneg (sq_nonneg ‖u‖) hQm0; linarith
  have hsS : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := (ε / (3 * κ * (Real.sqrt S + 1))) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨A0, hA0t, -⟩ := ((htail.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop (1 : ℝ))).exists
  set T := C₀ * Kb * (volume (Metric.closedBall (0 : E) A0)).toReal with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hMs : Tendsto (fun n => 3 * κ * Real.sqrt S *
      Real.sqrt (hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η)))
      atTop (𝓝 0) := by
    have := (hM.sqrt).const_mul (3 * κ * Real.sqrt S)
    rwa [Real.sqrt_zero, mul_zero] at this
  have hEs : Tendsto (fun n => κ * T * ‖P1CovData.Emat Wh n u P.η0‖) atTop (𝓝 0) := by
    have := hE2.const_mul (κ * T)
    rwa [mul_zero] at this
  have htl0 : 0 ≤ tail A0 := (hs2_nonneg _).trans (htail_le A0 0)
  have hsq : κ * (Real.sqrt S * Real.sqrt (tail A0)) < ε / 3 := by
    have h1 : Real.sqrt (tail A0) < ε / (3 * κ * (Real.sqrt S + 1)) := by
      rw [show ε / (3 * κ * (Real.sqrt S + 1)) = Real.sqrt δ by
        rw [hδdef, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt htl0 hA0t
    have h2 : κ * (Real.sqrt S * Real.sqrt (tail A0)) ≤
        κ * ((Real.sqrt S + 1) * Real.sqrt (tail A0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hκ.le
    have h3 : κ * ((Real.sqrt S + 1) * Real.sqrt (tail A0)) < κ * ((Real.sqrt S + 1) *
        (ε / (3 * κ * (Real.sqrt S + 1)))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 (by positivity)) hκ
    have h4 : κ * ((Real.sqrt S + 1) * (ε / (3 * κ * (Real.sqrt S + 1)))) = ε / 3 := by
      field_simp
    linarith
  filter_upwards [hF1ev, hu𝒰, h0𝒰, hHSb, hEc, hM.eventually (eventually_le_nhds one_pos),
    hMs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)),
    hEs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with n hFn hun h0n hbn' hcn hMn hMsn hEsn
  rw [Real.dist_eq, sub_zero, P1CovData.nuisK_eq hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ) Wh n u η]
  have hsa : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n u η).eigenvalues i := fun i =>
    (min_le_left _ _).trans (hFn u hun η hηa i).1
  have hsb : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n 0 η).eigenvalues i := fun i =>
    (min_le_left _ _).trans (hFn 0 h0n η hηa i).1
  have hsc : ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n u P.η0).eigenvalues i := fun i =>
    (min_le_left _ _).trans (hFn u hun P.η0 hη0a' i).1
  have hMeq : P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η - P1CovData.Emat Wh n u P.η0 =
      P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η := sub_right_comm _ _ _
  have hSb : hs2 (P1CovData.Emat Wh n 0 η) ≤ S := by
    have := le_abs_self Cd; have := mul_nonneg (sq_nonneg ‖u‖) hQm0; linarith
  have hSc : hs2 (P1CovData.Emat Wh n u P.η0) ≤ S := by have := abs_nonneg Cd; linarith
  have hSM : hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n 0 η - P1CovData.Emat Wh n u P.η0) ≤ S := by
    rw [hMeq]; have := abs_nonneg Cd; have := mul_nonneg (sq_nonneg ‖u‖) hQm0; linarith
  obtain ⟨hTb, hdiff⟩ := P1CovData.band_split Wh n ((P.p1CovC L Kd x Δ).measurable_rE n 0 η) hKb (hgb n) hC₀
    (hgD n) (A := A0)
  have hmain := abs_klPart_mixed_le (P1CovData.Emat_isHermitian Wh n u η) (P1CovData.Emat_isHermitian Wh n 0 η)
    (P1CovData.Emat_isHermitian Wh n u P.η0) hc0 hc1 hsa hsb hsc hSb hSc hSM hT0 hTb
  have hB2 : hs2 (P1CovData.Emat Wh n 0 η - l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0
      ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
        (fun p => (Metric.closedBall (0 : E) A0).indicator ((P.p1CovC L Kd x Δ).rE n 0 η) p.1)) ≤ tail A0 := by
    have e : P1CovData.Emat Wh n 0 η = l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0
        ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹) (fun p => (P.p1CovC L Kd x Δ).rE n 0 η p.1) := rfl
    rw [e, hdiff]
    exact htail_le A0 n
  have hsB : Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n 0 η - l2Mat (csMeas volume)
      (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
        (fun p => (Metric.closedBall (0 : E) A0).indicator ((P.p1CovC L Kd x Δ).rE n 0 η) p.1))) ≤
      Real.sqrt S * Real.sqrt (tail A0) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB2) hsS
  rw [hMeq] at hmain
  have e1 : κ * (3 * (Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 -
      P1CovData.Emat Wh n 0 η)))) = 3 * κ * Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n u η -
      P1CovData.Emat Wh n u P.η0 - P1CovData.Emat Wh n 0 η)) := by ring
  have e2 := mul_le_mul_of_nonneg_left hsB hκ.le
  have e3 : κ * (T * ‖P1CovData.Emat Wh n u P.η0‖) = κ * T * ‖P1CovData.Emat Wh n u P.η0‖ := by ring
  calc _ ≤ _ := hmain
    _ = κ * (3 * (Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n u η - P1CovData.Emat Wh n u P.η0 -
          P1CovData.Emat Wh n 0 η)))) + κ * (Real.sqrt S * Real.sqrt (hs2 (P1CovData.Emat Wh n 0 η -
          l2Mat (csMeas volume) (csBasis (P.p1CovC L Kd x Δ).f0 ((P.p1CovC L Kd x Δ).x n) (Wh.W n)⁻¹)
            (fun p => (Metric.closedBall (0 : E) A0).indicator ((P.p1CovC L Kd x Δ).rE n 0 η) p.1)))) +
          κ * (T * ‖P1CovData.Emat Wh n u P.η0‖) := by ring
    _ < ε := by linarith

end NlBetaFamily

end MLEJets.NlBeta
