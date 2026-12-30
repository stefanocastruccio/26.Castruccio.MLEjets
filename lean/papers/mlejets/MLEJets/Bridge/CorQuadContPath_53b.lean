import Mathlib
import MLEJets.Bridge.ContPathBoundarySharp_53b

/-!
# `cor:quad`(a) for the concrete continuous-path estimator, design (I)

Paper: `main_part1.tex`, Corollary `cor:quad`(a): the jet is `τ = log μ₀` and one boundary coefficient
`θ₁ = μ₁/μ₀` (`J = 1`, `γ₁ = d/2`, e.g. Matérn `d = 4`). `cor_quad_a` (`MLEJets/QuadCor.lean`) takes the limit of
`prop:quad`(a) (`hlimit`), the equivalents `quad-eq:DN` (`hD0`, `hD1`) and the information asymptotics as
hypotheses. Here `hlimit` (`prop_quad_a_iid_contPath_53b`), `hD0` (`contD_zero_equiv_53b`) and `hD1`
(`contD_boundary_equiv_53b`, the sharp log constant) are **proved** for the concrete estimator; `B₁` and `e₁` are
the explicit constants `ballConst_53b` (`= ∫_{B₁}F₀² = |B₁|`) and `e1Const_53b`
(`= ∫_{B₁}|u|^{-d}1_{|u|>1/2}ẽ₁(û)²du / log 2 = ‖ẽ₁‖²` by polar coordinates).

* **`cor_quad_a_iid_contPath_53b`**.

What remains: the design side of `prop:quad`(a) (`hcoup`, `lem:quadleak`(I)), and the information asymptotics
`I^eff_n(τ) ∼ n/2`, `I^eff_n(θ₁) ∼ |D|e₁/(2d(2π)^d) log n` (`thm:gdlan`(a), `eff_info_equiv`) with `log(1/h)/log n → 1/d`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology

namespace MLEJets.ContPathBridgeR53b

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x

variable {d : ℕ}

/-- `B₁ = ∫_{B₁}F₀²` (`= |B₁|`). -/
noncomputable def ballConst_53b {J : ℕ} (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) : ℝ :=
  ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ 0 u * profC_52s e γ 0 u

/-- `e₁ = 2C₁/(L/2π)^d` (`= ‖ẽ₁‖²`), so that `D_{N,11} ∼ ½e₁(L/2π)^d log N`. -/
noncomputable def e1Const_53b (d : ℕ) (L : ℝ) (e : Fin 2 → Freq d → ℝ) : ℝ :=
  2 * bdConst_53b d L e 1 / (L / (2 * π)) ^ (d : ℝ)

/-- **`cor:quad`(a), design (I), for the concrete continuous-path estimator** (`J = 1`, `γ₁ = d/2`): the limit
`D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z ~ N(0, κ_χ G⁻¹)`, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ B₁) n/N^d` and
`I^eff_n(θ₁)V₁ → 1/(a eff χ)`. -/
theorem cor_quad_a_iid_contPath_53b {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μT : ι → (Freq d → ℝ) × Ωd → EuclideanSpace ℝ (Fin 2)}
    (hmT : ∀ i, AEMeasurable (μT i) ((gaussianField (specMeasure_52s f)).prod ν))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (e2 : ι → (Fin d → ℤ) → ℝ)
    (he0 : ∀ i, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), e2 i k ≤ C * h i ^ (d : ℝ))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0)
    {V0 V1 n Ieffτ Ieffθ : ι → ℝ} {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 1)
    (hIτ : Ieffτ ~[l] fun i => n i / 2)
    (hIθ : Ieffθ ~[l] fun i => Dvol * e1Const_53b d L e / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i))
    (hlog : Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / (d : ℝ))))
    (hnpos : ∀ᶠ i in l, 0 < Real.log (n i)) :
    (TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun i => Ieffτ i * V0 i) ~[l]
      (fun i => (2 * π) ^ (d : ℝ) / (Dvol * eff * ballConst_53b e γ) * (n i / (h i ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun i => Ieffθ i * V1 i) l (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hlimit := prop_quad_a_iid_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK
    hcont hm hmod ν hmT hZ ha0 ha hh e2 he0 he η hη0 hη hcoup
  have hB1 : 0 < ballConst_53b e γ :=
    integral_profC_sq_pos_52s HV HC.e_even hd 0 (by rw [hγ0]; linarith) (HC.e_ne 0)
  have hX : 0 < (L / (2 * π)) ^ (d : ℝ) := by positivity
  have hC1 := bdConst_pos_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK (K₀ := K₀) HC.e_ne 1 hγ1
  have he1 : 0 < e1Const_53b d L e := by unfold e1Const_53b; positivity
  have hhb : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh (Ioo_mem_nhdsGT one_pos)
  have hD0 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) ~[l] fun i =>
      1 / 2 * ((d : ℝ) * ballConst_53b e γ) * (L / (2 * π)) ^ (d : ℝ) * (h i ^ (-a)) ^ ((d : ℝ) - 2 * 0) /
        ((d : ℝ) - 2 * 0) :=
    (contD_zero_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK (b := b) (K₀ := K₀) ha0
      hh).congr_right (Eventually.of_forall fun i => by simp only [rpow_natCast, ballConst_53b])
  have hD1 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) ~[l] fun i =>
      1 / 2 * e1Const_53b d L e * (L / (2 * π)) ^ (d : ℝ) * Real.log (h i ^ (-a)) := (contD_boundary_equiv_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK HC.e_ne 1 hγ1 ha0
    hh).congr_right (Eventually.of_forall fun i => by
      unfold e1Const_53b
      field_simp)
  exact MLEJets.Quad.cor_quad_a hlimit hdR ha0 hB1 he1 hL hDvol heff hhb (fun i => rfl) hD0 hD1 hV0 hV1
    hIτ hIθ hlog hnpos

/-- `e_j = (d - 2γ_j)∫_{B₁}F_j²` (`= ‖ẽ_j‖²` by polar coordinates), so that
`D_{N,jj} ∼ ½e_j(L/2π)^d N^{d-2γ_j}/(d-2γ_j)`. -/
noncomputable def ejConst_53b {J : ℕ} (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) : ℝ :=
  ((d : ℝ) - 2 * γ j) * ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u

/-- **The asymptotic variance of an interior coordinate, concrete estimator**: with `V_j = κ_χ G_j/D_{N,jj}`,
`κ_χ = L^d/(|D| eff χ)`, `V_j ∼ K N^{-(d-2γ_j)}`, `K = 2(d-2γ_j)(2π)^d G_j/(|D| eff χ e_j)` (the hypothesis `hV` of
`cor_quad_b`). -/
theorem contV_equiv_53b {J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
    {χ : Freq d → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    {V : ι → ℝ}
    (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j) :
    V ~[l] fun i => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j) *
      (h i ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
  have hx : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have he : 0 < ejConst_53b e γ j := mul_pos hx hI
  have hDN : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j) ~[l] fun i =>
      1 / 2 * ejConst_53b e γ j * (L / (2 * π)) ^ (d : ℝ) * (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) /
        ((d : ℝ) - 2 * γ j) :=
    (contD_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j (by linarith)).congr_right
      (Eventually.of_forall fun i => by
        simp only [ejConst_53b, rpow_natCast]
        field_simp)
  have hN : ∀ᶠ i in l, 0 < h i ^ (-a) := (cutoff_bounds_53b ha0 hh).mono fun i hb => by
    linarith [hb.2.2.1, hb.2.2.2]
  refine (MLEJets.Quad.quad_V_lt hj he hL hDvol heff hN hDN hV).congr_right (hN.mono fun i hi => ?_)
  simp only
  rw [rpow_neg hi.le]
  have : 0 < (h i ^ (-a)) ^ ((d : ℝ) - 2 * γ j) := rpow_pos_of_pos hi _
  field_simp

/-- **`cor:quad`(b) for the concrete continuous-path estimator** (a coordinate of order `γ_j < d/2`): the variance
input `V_j ∼ K N^{-(d-2γ_j)}` is proved (`contV_equiv_53b`); the information bounds (`gd-cor:rates`(b),
`prop:quorders`) remain hypotheses, as in `cor_quad_b`. -/
theorem cor_quad_b_contPath_53b {J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : Freq d → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff) (hGj : 0 < Gj)
    {V : ι → ℝ}
    (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j)
    {q : ℕ} {n : ι → ℝ} {I : ι → Matrix (Fin q) (Fin q) ℝ} {Jn : ι → Fin q → ℝ} {C₁ c C cJ : ℝ} (j' : Fin q)
    (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hC : 0 < C) (hcJ : 0 < cJ) (hn : ∀ᶠ i in l, 0 < n i)
    (hIup : ∀ᶠ i in l, I i j' j' ≤ C₁ * n i ^ (1 - 2 * γ j / d))
    (hJ : ∀ i a, 0 < Jn i a)
    (hlow : ∀ i v, c * ∑ a, v a ^ 2 * Jn i a ≤ GaussianLean.Skeleton.LK.quad (I i) v)
    (hdiag : ∀ i a, I i a a ≤ C * Jn i a)
    (hJj : ∀ᶠ i in l, cJ * n i ^ (1 - 2 * γ j / d) ≤ Jn i j') :
    let K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
    (∀ᶠ i in l, I i j' j' * V i ≤ C₁ * (2 * K) * (n i / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    (∀ᶠ i in l, c / C * (c * cJ) * (K / 2) * (n i / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤
      1 / (I i)⁻¹ j' j' * V i) := by
  intro K
  have hx : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have he : 0 < ejConst_53b e γ j := mul_pos hx hI
  have hKpos : 0 < K := by simp only [K]; positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : ∀ᶠ i in l, 0 < n i ∧ 0 < h i ^ (-a) := by
    filter_upwards [hn, cutoff_bounds_53b ha0 hh] with i hni hb
    exact ⟨hni, by linarith [hb.2.2.1, hb.2.2.2]⟩
  exact MLEJets.Quad.cor_quad_b j' hdR hKpos hC₁ hc hC hcJ hpos
    (contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV) hIup hJ hlow hdiag hJj

end MLEJets.ContPathBridgeR53b
