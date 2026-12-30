import MLEJets.W.NlBetaAffHFieldBox
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffHField
import MLEJets.Bridge.K2r.W_NlBetaAffNoiseRem

/-! Generated (version 51m): the theorems of `W/NlBetaAffHFieldBox.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 2000000 in
/-- **`hfield` in remainder form from scalar design conditions** (see the module docstring). -/
theorem aff_hfield_rem_of_design_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n)) (hLT : Tendsto L atTop atTop)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λ₃ Λb : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / Nf n)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (hS1 : ∀ᶠ n in atTop, 2 / L n * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ)
    (hS2 : ∀ᶠ n in atTop, maternCa (a η0) * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂)
    (hS3 : ∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) ≤ Λ₃)
    {c₁ cK : ℝ} (hc₁ : 0 < c₁) (hcK : 0 < cK) (hcKN : ∀ᶠ n in atTop, cK * Nf n ≤ Kp n)
    (hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      c₁ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * Nf n ^ d)
    (hK0 : ∀ᶠ n in atTop, 0 < K n) (hεK : Tendsto (fun n => Kp n ^ d / (θ n ^ 2 * (K n : ℝ))) atTop (𝓝 0)) :
    ∃ (c₁' C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁' ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c₁' * (u 0 ^ 2 + u 1 ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).nv n u - σ0sq) ^ 2) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set NR := fun n => P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  have haη := ha η0
  have hCa := maternCa_pos haη
  set Ca := maternCa (a η0)
  -- `2/Lₙ → 0`
  have h2L : Tendsto (fun n => 2 / L n) atTop (𝓝 0) := by
    have := hLT.inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Pi.inv_apply, div_eq_mul_inv]
  have hsmall : ∀ x : ℝ, 0 < x → ∀ᶠ n in atTop, 2 / L n ≤ x := fun x hx =>
    h2L.eventually (ge_mem_nhds hx)
  have hmin : 0 < min (min (Wq.h) (α / 2)) (min 1 (min (1 / (2 * Ca)) ((d : ℝ) / (8 * Ca)))) := by
    have : 0 < α / 2 := by linarith
    positivity
  obtain ⟨c', C', hc', hC', H⟩ := aff_field_lower_core_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hDi hx m hmd hβm h hh
    hh0 hfill Kp hKp hKpT hKpN ρ hρT hρK hρr hα.le hβα Nf hNf hLN θ hθ hθ0 (Λ := Λ) (Λ₂ := Λ₂) (B0 := B 0)
    (Bs := B 0 + Λ₃) hΛ₁ hΛb Δ rfl (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ NR n}) (by
      filter_upwards [hLT.eventually_gt_atTop 0, hsmall _ hmin, hS1, hS2, hS3, hKpT.eventually_ge_atTop 1]
        with n hL0 hLs hS1n hS2n hS3n hKp1 u hu
      have hbox : ∀ i, |Δ n i * (WithLp.toLp 2 u) i| ≤ B i := hu.1
      have hnear : |Δ n 1 * (WithLp.toLp 2 u) 1| < 2 / L n := hu.2
      have hb0 : |Δ n 0 * u 0| ≤ B 0 := hbox 0
      have hΛ₁0 : 0 ≤ Λ₁ := by obtain ⟨k, hk⟩ := hΛ₁.exists; exact (abs_nonneg _).trans hk
      set v1 := Δ n 1 * u 1
      have hv1 : |v1| ≤ 2 / L n := hnear.le
      have hm1 := hLs.trans (min_le_left _ _)
      have hm2 := hLs.trans (min_le_right _ _)
      have hA1 : 2 / L n ≤ Wq.h := hm1.trans (min_le_left _ _)
      have hA2 : 2 / L n ≤ α / 2 := hm1.trans (min_le_right _ _)
      have hA3 : 2 / L n ≤ 1 := hm2.trans (min_le_left _ _)
      have hA4 : 2 / L n ≤ 1 / (2 * Ca) := (hm2.trans (min_le_right _ _)).trans (min_le_left _ _)
      have hA5 : 2 / L n ≤ (d : ℝ) / (8 * Ca) := (hm2.trans (min_le_right _ _)).trans (min_le_right _ _)
      have hv0 : 0 ≤ |v1| := abs_nonneg _
      have hlogK : 0 ≤ Real.log ((a η0 + Kp n ^ 2) / a η0) :=
        Real.log_nonneg (by rw [le_div_iff₀ haη]; nlinarith [sq_nonneg (Kp n)])
      refine ⟨by linarith [neg_abs_le v1], by linarith, by linarith, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left (hv1.trans hA4) (by positivity : (0 : ℝ) ≤ 2 * Ca)
        rwa [mul_one_div_cancel (by positivity)] at this
      · have := mul_le_mul_of_nonneg_left (hv1.trans hA5) (by positivity : (0 : ℝ) ≤ 8 * Ca)
        rw [mul_div_cancel₀ _ (by positivity)] at this
        linarith
      · exact (mul_le_mul_of_nonneg_right hv1 hlogK).trans hS1n
      · have hX : 0 ≤ 1 + Real.log 3 + Real.log (Kp n) + Λ₁ := by
          have h1 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          have h2 : 0 ≤ Real.log (Kp n) := Real.log_nonneg hKp1
          linarith
        calc Ca * |v1| * (1 + Real.log 3 + Real.log (Kp n) + Λ₁)
            ≤ Ca * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) := by gcongr
          _ ≤ Λ₂ := hS2n
      · intro ω hω
        have hωK : ‖ω‖ ≤ Kp n := hω.2
        have hlo : Real.log (a η0) ≤ Real.log (a η0 + ‖ω‖ ^ 2) :=
          Real.log_le_log haη (le_add_of_nonneg_right (by positivity))
        have hhi : Real.log (a η0 + ‖ω‖ ^ 2) ≤ Real.log (a η0 + Kp n ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith [norm_nonneg ω])
        have hlab : |Real.log (a η0 + ‖ω‖ ^ 2)| ≤ |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le (Real.log (a η0)), abs_nonneg (Real.log (a η0 + Kp n ^ 2))]
          · linarith [le_abs_self (Real.log (a η0 + Kp n ^ 2)), abs_nonneg (Real.log (a η0))]
        have hin : |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| ≤
            2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_two]; linarith
        have hY : 0 ≤ 2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)| := by positivity
        calc |Δ n 0 * u 0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))|
            ≤ |Δ n 0 * u 0| + |v1| * |2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ B 0 + 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) := by
              gcongr
          _ ≤ B 0 + Λ₃ := by linarith)
  set ε : ℕ → ℝ := fun n => C' * |Kp n ^ d / (θ n ^ 2 * (K n : ℝ))|
  have hε : Tendsto ε atTop (𝓝 0) := by simpa using hεK.abs.const_mul C'
  refine ⟨c' * c₁ * cK ^ d, 0, ε, by positivity, hε, fun n => by positivity, ?_⟩
  filter_upwards [H, hcKN, hord, hKpT.eventually_ge_atTop 0, hK0] with n hn hcKn hordn hKp0 hK0n u hu
  set t := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).nv n u - σ0sq
  have Hn : c' * ((Δ n 0 * u 0) ^ 2 + (Δ n 1 * u 1) ^ 2) * Kp n ^ d - C' * ((|t| / θ n) ^ 2 * Kp n ^ d) ≤
      ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace := by
    have := hn u.ofLp (by simpa using hu)
    simpa only [WithLp.toLp_ofLp] using this
  have h0 : c₁ ≤ Δ n 0 ^ 2 * Nf n ^ d := by
    have := hordn 0
    rwa [show (Fin.castSucc (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl] at this
  have h1 : c₁ ≤ Δ n 1 ^ 2 * Nf n ^ d := by
    have := hordn 1
    rwa [show (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl] at this
  have hv := vsq_Kp_ge (u0 := u 0) (u1 := u 1) (hNf n).le hcK.le hcKn h0 h1
  have hv' := mul_le_mul_of_nonneg_left hv hc'.le
  have hKpos : (0 : ℝ) < K n := by exact_mod_cast hK0n
  have hrem : ε n * ((K n : ℝ) * t ^ 2) = C' * ((|t| / θ n) ^ 2 * Kp n ^ d) := by
    have hθn := hθ0 n
    have hq : 0 ≤ Kp n ^ d / (θ n ^ 2 * (K n : ℝ)) := by
      have := pow_nonneg hKp0 d; positivity
    simp only [ε]
    rw [abs_of_nonneg hq, div_pow, sq_abs]
    field_simp
  have e : c' * c₁ * cK ^ d * (u 0 ^ 2 + u 1 ^ 2) = c' * (c₁ * cK ^ d * (u 0 ^ 2 + u 1 ^ 2)) := by ring
  rw [hrem]
  linarith

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` discharged up to scalar design conditions**
(`affFamilyK_nlbeta_c_box_rem` with `aff_hfield_rem_of_design`): the field bound of (ID1) is no longer an input; what
remains of `htr` is the choice of the sequences `h, K', ρ, θ, N` and the scalar conditions on them (all elementary
limits for `N = Nₙ`, `K' = c_KN`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `α = (2β₀−d)/4`, `m` large), and `hord`
(`linkNlBeta_natΔ_orders`). Still named: `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_design_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n)) (hLT : Tendsto L atTop atTop)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λ₃ Λb : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / Nf n)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (hS1 : ∀ᶠ n in atTop, 2 / L n * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ)
    (hS2 : ∀ᶠ n in atTop, maternCa (a η0) * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂)
    (hS3 : ∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) ≤ Λ₃)
    {cΔ cK : ℝ} (hcΔ : 0 < cΔ) (hcK : 0 < cK) (hcKN : ∀ᶠ n in atTop, cK * Nf n ≤ Kp n)
    (hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * Nf n ^ d)
    (hεK : Tendsto (fun n => Kp n ^ d / (θ n ^ 2 * (K n : ℝ))) atTop (𝓝 0))
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := aff_hfield_rem_of_design_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ
    A0 w Cn B hDi hx m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα Nf hNf hLN hLT θ hθ hθ0
    hΛ₁ hΛb hS1 hS2 hS3 hcΔ hcK hcKN hord (hK.eventually_gt_atTop 0) hεK
  exact affFamilyK_nlbeta_c_box_rem_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hc₁ ε hε hε0 hfield hd3 hfarC hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`affFamilyK_nlbeta_c_box_design` with `N = max(N_K, 1)`**: the conditions `hNf`, `hLN`, `hLT` and `hord`
are discharged (`Nf_max_props`, `tendsto_L_of_K`, `linkNlBeta_natΔ_orders`). -/
theorem affFamilyK_nlbeta_c_box_design'_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λ₃ Λb : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / max (noiseFreq β0 (K n)) 1)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (hS1 : ∀ᶠ n in atTop, 2 / L n * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ)
    (hS2 : ∀ᶠ n in atTop, maternCa (a η0) * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂)
    (hS3 : ∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) ≤ Λ₃)
    {cK : ℝ} (hcK : 0 < cK) (hcKN : ∀ᶠ n in atTop, cK * max (noiseFreq β0 (K n)) 1 ≤ Kp n)
    (hεK : Tendsto (fun n => Kp n ^ d / (θ n ^ 2 * (K n : ℝ))) atTop (𝓝 0))
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  obtain ⟨hNf, hLN, hNe⟩ := Nf_max_props hβ0 hL
  obtain ⟨⟨cΔ, CΔ, hcΔ, hordN⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  have hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 *
        max (noiseFreq β0 (K n)) 1 ^ d := by
    filter_upwards [hordN, hK.eventually_ge_atTop 1] with n hn hK1 j
    rw [hNe n hK1]; exact (hn j).1
  exact affFamilyK_nlbeta_c_box_design_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα
    (fun n => max (noiseFreq β0 (K n)) 1) hNf hLN (tendsto_L_of_K hβ0 hL hK) θ hθ hθ0 hΛ₁ hΛb hS1 hS2 hS3 hcΔ
    hcK hcKN hord hεK hd3 hfarC hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` fully discharged**: the sequences are
`N = max(N_K, 1)`, `K' = N`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `h = C_h max(K,1)^{−1/d}`, `α = (2β₀−d)/4`,
and an order `m` with `d ≤ m`, `2β₀ < 2m + 2`, `closeExp d m < 1 − d/(2β₀)` (`exists_closeExp_order`). Still named:
`hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_htr_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  have hdβ : (d : ℝ) < 2 * β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    exact h1
  obtain ⟨m, hmd, hβm, hm⟩ := exists_closeExp_order hd hdβ
  obtain ⟨hθ0, hθ, hεK, hKpT⟩ := aff_theta_props (d := d) hK hdβ one_pos
  obtain ⟨hρT, hρK, hρr⟩ := aff_rho_props hd hKpT
  obtain ⟨hh, hh0, hfeq, hKp, hKpN⟩ := aff_fill_props hd hK hβ0 hCh one_pos hm
  obtain ⟨hNf, hLN, -⟩ := Nf_max_props hβ0 hL
  obtain ⟨hΛ₁, hΛb, hS1, hS2, hS3⟩ := aff_scalar_logs hNf hLN (tendsto_L_of_K hβ0 hL hK) one_pos (ha η0)
    (maternCa (a η0)) (maternCa_pos (ha η0)).le
  have hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hfeq] with n hn he y hy
    obtain ⟨i, hi⟩ := hn y hy
    exact ⟨i, hi.trans_eq he⟩
  have hα : 0 < (2 * β0 - d) / 4 := by linarith
  have hβα : (d : ℝ) < 2 * (β0 - (2 * β0 - d) / 4) := by linarith
  exact affFamilyK_nlbeta_c_box_design'_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm _ hh hh0 hfillh _ hKp hKpT hKpN _ hρT hρK hρr hα hβα
    _ hθ hθ0 (Eventually.of_forall hΛ₁) (Eventually.of_forall hΛb) hS1 hS2 hS3 one_pos
    (Eventually.of_forall fun n => le_rfl) hεK hd3 hfarC hfar hb hdes

end MLEJets.NlBetaW
end
