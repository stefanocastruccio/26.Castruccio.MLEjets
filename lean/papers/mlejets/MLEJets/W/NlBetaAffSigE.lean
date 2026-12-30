import MLEJets.NlBetaAffSigE
import MLEJets.NlBetaAffLinkWide
import MLEJets.NlBetaAffSigD
import MLEJets.W.NlBetaAffTailDerK

/-!
# `hSig` of `affFamilyK_nlbeta_c_box_SigD`: the derivative of `Σₙ` for `affModelK`

* `clm_eq_of_single` (general): two linear forms on `Fin q → ℝ` agreeing on the `eₖ` are equal.
* `affSig_hasFDerivAt`: at `u⁰` with `|Δ₀u⁰₀| < T₀`, `|Δ₁u⁰₁| < c ≤ (β₀ − βm)/2`, `Mc ≤ β₀ − d/2`, `McLₙ ≤ 8M`,
  every entry of `u ↦ Σₙ(u)` has derivative `∑ₖ (affDerA u⁰ eₖ)ᵢₗ·projₖ` (`f_u = f₀e^{s(u)}` by
  `affNlBeta_ratio`, `nv(u) = σ₀²e^{Δₑuₑ/σ₀²}`, `hasFDerivAt_integral_expAff` with the `affEnv_moment_int` bound).
* `affSig_cyl`: the `hSig` input of `affFamilyK_nlbeta_c_box_SigD`, with no named input.
* **`affFamilyK_nlbeta_c_box_Far`**: `thm:part2`(c) for `affModelK` on the boxes; named analytic input: `hfar` only.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix InnerProductSpace

theorem clm_eq_of_single {q : ℕ} (f g : (Fin q → ℝ) →L[ℝ] ℝ)
    (h : ∀ k, f (Pi.single k 1) = g (Pi.single k 1)) : f = g := by
  ext v
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin q → ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  simp only [map_smul, h]

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 3200000 in
theorem affSig_hasFDerivAt (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (hK : 1 ≤ K n) (T0 c : ℝ) (hc0 : 0 ≤ c)
    (hcb : c ≤ Wq.h)
    (hcβ : max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2 * c ≤ β0 - d / 2)
    (hcL : max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2 * c * L n ≤
      8 * max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2)
    (u0 : Fin (2 + 1) → ℝ)
    (h0 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u0 0| < T0)
    (h1 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u0 1| < c)
    (i l : Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) :
    HasFDerivAt (fun u : Fin (2 + 1) → ℝ =>
        ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n u η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ) i l)
      (∑ k : Fin (2 + 1), (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u0 (Pi.single k 1)) i l •
        (ContinuousLinearMap.proj k : (Fin (2 + 1) → ℝ) →L[ℝ] ℝ)) u0 := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  set Δ := P.natΔ L K xd σ0sq
  set m : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => lamE (noiseFreq β0 (K n))⁻¹ ω
  set δ := M * c with hδdef
  have hint := affEnv_moment_int a ha hdm hmβ Wq τ0 η0 hd L K hL hD σ0sq hσ n δ hK (by positivity) hcβ hcL
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hm1 : ∀ ω, 1 ≤ m ω := fun ω => one_le_lamE _ ω
  set ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => 2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)
  have hℓb : ∀ ω, |ℓ ω| ≤ M * m ω := fun ω => link_centred_β_env a ha hdm hmβ Wq τ0 η0 L K hL n hK ω
  have hℓm : Measurable ℓ := by simp only [ℓ]; fun_prop
  set cf : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => Real.cos ⟪ω, C.x n i - C.x n l⟫_ℝ * P.f0 ω
  have hcfm : Measurable cf := by
    have : Measurable fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, C.x n i - C.x n l⟫_ℝ := by fun_prop
    exact this.mul P.f0_meas
  set S : Set (Fin (2 + 1) → ℝ) := {u | |Δ n 0 * u 0| < T0 ∧ |Δ n 1 * u 1| < c}
  have hSo : IsOpen S := by
    exact (isOpen_lt (f := fun u : Fin (2 + 1) → ℝ => |Δ n 0 * u 0|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun u : Fin (2 + 1) → ℝ => |Δ n 1 * u 1|) (by fun_prop) continuous_const)
  have hS : S ∈ 𝓝 u0 := hSo.mem_nhds ⟨h0, h1⟩
  -- the envelope
  have henv : ∀ ω, ∀ u ∈ S, Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) ≤ Real.exp T0 * Real.exp (δ * m ω) :=
    fun ω u hu => by
      have hs : |Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω| ≤ T0 + δ * m ω := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (Δ n 1 * u 1) (ℓ ω)]
        have : |Δ n 1 * u 1| * |ℓ ω| ≤ c * (M * m ω) := mul_le_mul hu.2.le (hℓb ω) (abs_nonneg _) hc0
        calc |Δ n 0 * u 0| + |Δ n 1 * u 1| * |ℓ ω| ≤ T0 + c * (M * m ω) := add_le_add hu.1.le this
          _ = T0 + δ * m ω := by rw [hδdef]; ring
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 ((le_abs_self _).trans hs)
  have hbd : ∀ ω, ∀ u ∈ S, |cf ω| * Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) * (|Δ n 0| + |Δ n 1| * |ℓ ω|) ≤
      Real.exp T0 * (|Δ n 0| + M * |Δ n 1|) * (m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω) := fun ω u hu => by
    have hcf : |cf ω| ≤ P.f0 ω := by
      simp only [cf]; rw [abs_mul, abs_of_pos (hf0 ω)]
      exact mul_le_of_le_one_left (hf0 ω).le (Real.abs_cos_le_one _)
    have hw : |Δ n 0| + |Δ n 1| * |ℓ ω| ≤ (|Δ n 0| + M * |Δ n 1|) * m ω := by
      have := mul_le_mul_of_nonneg_left (hℓb ω) (abs_nonneg (Δ n 1))
      nlinarith [hm1 ω, abs_nonneg (Δ n 0), abs_nonneg (Δ n 1)]
    have he := henv ω u hu
    have hmω := hm1 ω
    have hm2 : m ω ≤ m ω ^ 2 := by nlinarith
    calc |cf ω| * Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω) * (|Δ n 0| + |Δ n 1| * |ℓ ω|)
        ≤ P.f0 ω * (Real.exp T0 * Real.exp (δ * m ω)) * ((|Δ n 0| + M * |Δ n 1|) * m ω) := by
          have hfp := (hf0 ω).le
          gcongr
      _ ≤ Real.exp T0 * (|Δ n 0| + M * |Δ n 1|) * (m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω) := by
          have hX : 0 ≤ Real.exp T0 * (|Δ n 0| + M * |Δ n 1|) * Real.exp (δ * m ω) * P.f0 ω := by
            have := (hf0 ω).le; positivity
          nlinarith
  have hint0 : Integrable (fun ω => cf ω * Real.exp (Δ n 0 * u0 0 + Δ n 1 * u0 1 * ℓ ω)) := by
    refine Integrable.mono' (hint.const_mul (Real.exp T0)) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hcfm.mul (by fun_prop)).aestronglyMeasurable
    · have hcf : |cf ω| ≤ P.f0 ω := by
        simp only [cf]; rw [abs_mul, abs_of_pos (hf0 ω)]
        exact mul_le_of_le_one_left (hf0 ω).le (Real.abs_cos_le_one _)
      have he := henv ω u0 ⟨h0, h1⟩
      have hmω := hm1 ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |cf ω| * Real.exp (Δ n 0 * u0 0 + Δ n 1 * u0 1 * ℓ ω) ≤ P.f0 ω * (Real.exp T0 * Real.exp (δ * m ω)) := by
            have hfp := (hf0 ω).le
            gcongr
        _ ≤ Real.exp T0 * (m ω ^ 2 * Real.exp (δ * m ω) * P.f0 ω) := by
            have hX : 0 ≤ Real.exp T0 * Real.exp (δ * m ω) * P.f0 ω := by
              have := (hf0 ω).le; positivity
            nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hmω : 1 ≤ m ω ^ 2) hX]
  obtain ⟨Df, hDf, hDfv⟩ := hasFDerivAt_integral_expAff (μ := volume) 0 1 cf ℓ hcfm.aestronglyMeasurable
    hℓm.aestronglyMeasurable (Δ n 0) (Δ n 1) hS _ ((hint.const_mul _)) hbd hint0
  -- the noise part `σ₀²e^{Δₑuₑ/σ₀²}`
  set L2 : (Fin (2 + 1) → ℝ) →L[ℝ] ℝ := (Δ n 2 / σ0sq) • ContinuousLinearMap.proj 2
  have hL2 : ∀ u : Fin (2 + 1) → ℝ, L2 u = Δ n 2 * u 2 / σ0sq := fun u => by
    simp only [L2]
    change Δ n 2 / σ0sq * u 2 = _
    ring
  set e1 : ℝ := (1 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ) i l
  have hN := ((L2.hasFDerivAt (x := u0)).exp.const_mul σ0sq).mul_const e1
  have hT := hDf.add hN
  have hEq : (fun u : Fin (2 + 1) → ℝ =>
        ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n u η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ) i l) =ᶠ[𝓝 u0]
      (fun u : Fin (2 + 1) → ℝ => (∫ ω, cf ω * Real.exp (Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω)) +
        σ0sq * Real.exp (L2 u) * e1) := by
    filter_upwards [hS] with u hu
    have hlo : -(Wq.h) ≤ Δ n 1 * u 1 := by
      have := neg_abs_le (Δ n 1 * u 1); linarith [hu.2]
    show (∫ ω, Real.cos ⟪ω, C.x n i - C.x n l⟫_ℝ * C.F n (WithLp.toLp 2 u) η0 ω) +
      C.nv n (WithLp.toLp 2 u) * e1 = _
    rw [hL2]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hr := affNlBeta_ratio a ha hdm hmβ Wq τ0 η0 L Δ n (WithLp.toLp 2 u) ω (by rw [PiLp.toLp_apply]; exact hlo)
      have hFe : C.F n (WithLp.toLp 2 u) η0 ω = Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η0 ω) := rfl
      have hl : linG (Δ n 0) (Δ n 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)))
          (fun i => (WithLp.toLp 2 u : P2Vec (2 + 1)) i) = Δ n 0 * u 0 + Δ n 1 * u 1 * ℓ ω := by
        simp only [linG, ℓ]; ring
      rw [hl, div_eq_iff (hf0 ω).ne'] at hr
      simp only [cf]
      rw [hFe, hr]; ring
  refine (hT.congr_of_eventuallyEq hEq).congr_fderiv ?_
  refine clm_eq_of_single _ _ fun k => ?_
  have hR : (∑ j : Fin (2 + 1), (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u0 (Pi.single j 1)) i l •
      (ContinuousLinearMap.proj j : (Fin (2 + 1) → ℝ) →L[ℝ] ℝ)) (Pi.single k 1) =
      (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u0 (Pi.single k 1)) i l := by
    simp [Pi.single_apply]
  rw [hR]
  show Df (Pi.single k 1) + e1 * (σ0sq * (Real.exp (L2 u0) * L2 (Pi.single k 1))) = _
  rw [hDfv]
  show _ = (∫ ω, Real.cos ⟪ω, C.x n i - C.x n l⟫_ℝ *
      (Real.exp (Δ n 0 * u0 0 + Δ n 1 * u0 1 * ℓ ω) *
        (Δ n 0 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 0 + Δ n 1 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 1 * ℓ ω) * P.f0 ω)) +
    Δ n 2 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 2 * Real.exp (Δ n 2 * u0 2 / σ0sq) * e1
  rw [hL2]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [cf, ℓ]; ring
  · rw [hL2]
    field_simp

set_option maxHeartbeats 3200000 in
/-- **`hSig` of `affFamilyK_nlbeta_c_box_SigD`** (no named input): on the cylinders (inside
`P2near(1, L, 4, 2·box)`, `affCyl_subset_near4`), `w ↦ Σₙ(w₁)` has entrywise derivative `∑ₖ(affDerA w₁ eₖ)·dzₖ`
(`affSig_hasFDerivAt` with `T₀ = 2B₀ + 1`, `c = 4/Lₙ`). -/
theorem affSig_cyl (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hdl : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt; simpa [linkNlBeta] using this
  have hgap : 0 < β0 - d / 2 := by linarith
  have hgm : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  set Mx := max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2
  have hM : 0 ≤ Mx := le_max_of_le_right zero_le_two
  have hcyl := affCyl_subset_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  have hLT := tendsto_L_of_K hβ0 hL hK
  filter_upwards [hcyl, hK.eventually_ge_atTop 1, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 * Mx / (β0 - d / 2)), hLT.eventually_ge_atTop (4 / (Wq.h))]
    with n hcn hK1 hL0 hLδ hLm j z hz i l
  have hcβ : Mx * (4 / L n) ≤ β0 - d / 2 := by
    rw [div_le_iff₀ hgap] at hLδ
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hcL : Mx * (4 / L n) * L n ≤ 8 * Mx := by
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']; linarith
  have hcb : 4 / L n ≤ Wq.h := by
    rw [div_le_iff₀ hgm] at hLm
    rw [div_le_iff₀ hL0]; linarith
  have hu := hcn j z hz
  have h0 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * z.1 0| < 2 * B 0 + 1 := by
    have : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * z.1 0| ≤ 2 * B 0 := hu.1 0
    linarith
  have h1 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1| < 4 / L n := hu.2
  have H := affSig_hasFDerivAt a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD A0 w Cn n hK1 (2 * B 0 + 1) (4 / L n)
    (by positivity) hcb hcβ hcL z.1 h0 h1 i l
  have H2 := (H.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).hasFDerivWithinAt (s := cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
  refine H2.congr_fderiv ?_
  ext v <;> simp

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, with `hSig` discharged** (`affSig_cyl`): the only named
analytic input left is `hfar` (`cor:far`(c) at `C₀ = 2`), plus the design inputs. -/
theorem affFamilyK_nlbeta_c_box_Far (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_SigD a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affSig_cyl a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hfar hb hdes

end MLEJets.NlBetaW
