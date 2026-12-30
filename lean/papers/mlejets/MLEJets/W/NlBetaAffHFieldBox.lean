import MLEJets.NlBetaAffHFieldBox
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffHField
import MLEJets.W.NlBetaAffNoiseRem

/-!
# `htr` of `thm:part2`(c) for `affModelK`: `hfield` (remainder form) on the near region from scalar design conditions

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by `prop:kl-ID`(c).

* **`aff_hfield_rem_of_design`**: the input `hfield` of `affFamilyK_nlbeta_c_box_rem`
  (`tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)²`, `εₙ → 0`, on `P2near ∩ P2box`) from
  `aff_field_lower_core` and `vsq_Kp_ge`, given the design sequences (`h`, `K'`, `ρ`, `θ`, `N`) and scalar
  conditions only: `|v₁| < 2/Lₙ` on the near region turns each condition on `v₁` into a condition on `Lₙ`, `K'ₙ`.
* **`affFamilyK_nlbeta_c_box_design`**: `thm:part2`(c) on the boxes with `hfield` replaced by these conditions.
* `Nf_max_props`, **`affFamilyK_nlbeta_c_box_design'`**: the same with `N = max(N_K, 1)`, so that `hNf`, `hLN`,
  `hLT` and `hord` are discharged (`linkNlBeta_natΔ_orders`).
* `aff_scalar_logs`: for `K' = c_KN` the logarithmic conditions `hΛ₁`, `hΛb`, `hS1`, `hS2`, `hS3` hold.
* `aff_theta_props`: `θ = N^{−(2β₀−d)/4}` gives `hθ0`, `hθ`, `hεK`; `K' = c_KN` gives `hKpT`.
* `aff_rho_props`: `ρ = K'^{1/2}` gives `hρT`, `hρK`, `hρr`.
* **`affFamilyK_nlbeta_c_box_htr`**: `thm:part2`(c) on the boxes with `htr` fully discharged (concrete sequences).
* `aff_fill_props`: `h = C_h max(K,1)^{−1/d}` gives `hh`, `hh0`, `hfillh` (from `hfill`), `hKp` (for `m` with
  `closeExp d m < 1 − d/(2β₀)`) and `hKpN`.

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
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 2000000 in
/-- **`hfield` in remainder form from scalar design conditions** (see the module docstring). -/
theorem aff_hfield_rem_of_design (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (B : Fin (2 + 1) → ℝ)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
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
  obtain ⟨c', C', hc', hC', H⟩ := aff_field_lower_core a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hDi hx m hmd hβm h hh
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

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` discharged up to scalar design conditions**
(`affFamilyK_nlbeta_c_box_rem` with `aff_hfield_rem_of_design`): the field bound of (ID1) is no longer an input; what
remains of `htr` is the choice of the sequences `h, K', ρ, θ, N` and the scalar conditions on them (all elementary
limits for `N = Nₙ`, `K' = c_KN`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `α = (2β₀−d)/4`, `m` large), and `hord`
(`linkNlBeta_natΔ_orders`). Still named: `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_design (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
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
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := aff_hfield_rem_of_design a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ
    A0 w Cn B hDi hx m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα Nf hNf hLN hLT θ hθ hθ0
    hΛ₁ hΛb hS1 hS2 hS3 hcΔ hcK hcKN hord (hK.eventually_gt_atTop 0) hεK
  exact affFamilyK_nlbeta_c_box_rem a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hc₁ ε hε hε0 hfield hd3 hfarC hfar hb hdes


/-- `N = max(N_K, 1)`: positive, `L = log N` for every `n`, and `N = N_K` once `K ≥ 1`. -/
lemma Nf_max_props {L : ℕ → ℝ} {K : ℕ → ℕ} (hβ0 : 0 < β0) (hL : ∀ n, L n = Lsc β0 (K n)) :
    (∀ n, 0 < max (noiseFreq β0 (K n)) 1) ∧ (∀ n, L n = Real.log (max (noiseFreq β0 (K n)) 1)) ∧
      ∀ n, 1 ≤ K n → max (noiseFreq β0 (K n)) 1 = noiseFreq β0 (K n) := by
  have hge : ∀ n, 1 ≤ K n → 1 ≤ noiseFreq β0 (K n) := fun n hn =>
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  refine ⟨fun n => lt_of_lt_of_le one_pos (le_max_right _ _), fun n => ?_, fun n hn => max_eq_left (hge n hn)⟩
  rw [hL n, Lsc]
  rcases Nat.eq_zero_or_pos (K n) with h0 | hpos
  · have hz : noiseFreq β0 (K n) = 0 := by
      simp only [noiseFreq, h0, Nat.cast_zero]
      exact Real.zero_rpow (by positivity)
    rw [hz, max_eq_right zero_le_one, Real.log_zero, Real.log_one]
  · rw [max_eq_left (hge n hpos)]

set_option maxHeartbeats 1000000 in
/-- **`affFamilyK_nlbeta_c_box_design` with `N = max(N_K, 1)`**: the conditions `hNf`, `hLN`, `hLT` and `hord`
are discharged (`Nf_max_props`, `tendsto_L_of_K`, `linkNlBeta_natΔ_orders`). -/
theorem affFamilyK_nlbeta_c_box_design' (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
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
  obtain ⟨⟨cΔ, CΔ, hcΔ, hordN⟩, -⟩ := linkNlBeta_natΔ_orders a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  have hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 *
        max (noiseFreq β0 (K n)) 1 ^ d := by
    filter_upwards [hordN, hK.eventually_ge_atTop 1] with n hn hK1 j
    rw [hNe n hK1]; exact (hn j).1
  exact affFamilyK_nlbeta_c_box_design a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα
    (fun n => max (noiseFreq β0 (K n)) 1) hNf hLN (tendsto_L_of_K hβ0 hL hK) θ hθ hθ0 hΛ₁ hΛb hS1 hS2 hS3 hcΔ
    hcK hcKN hord hεK hd3 hfarC hfar hb hdes


/-- **The logarithmic scalar conditions for `K' = c_KN`**: with `L = log N → ∞`, `c_K > 0`, `a > 0`, the conditions
`hΛ₁`, `hΛb`, `hS1`, `hS2`, `hS3` of `affFamilyK_nlbeta_c_box_design` hold with explicit constants. -/
theorem aff_scalar_logs {L Nf : ℕ → ℝ} (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n))
    (hLT : Tendsto L atTop atTop) {cK aa : ℝ} (hcK : 0 < cK) (haa : 0 < aa) (Ca : ℝ) (hCa : 0 ≤ Ca) :
    let ℓ := |Real.log cK|
    let c := Real.log ((aa + cK ^ 2) / aa)
    (∀ n, |Real.log (cK * Nf n / Nf n)| ≤ ℓ) ∧ (∀ n, |2 * (L n - Real.log (cK * Nf n))| ≤ 2 * ℓ) ∧
      (∀ᶠ n in atTop, 2 / L n * Real.log ((aa + (cK * Nf n) ^ 2) / aa) ≤ 2 * c + 4) ∧
      (∀ᶠ n in atTop, Ca * (2 / L n) * (1 + Real.log 3 + Real.log (cK * Nf n) + ℓ) ≤
        Ca * (2 * (1 + Real.log 3 + 2 * ℓ) + 2)) ∧
      (∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log aa| + |Real.log (aa + (cK * Nf n) ^ 2)|) ≤
        8 + 4 * |Real.log aa| + 2 * c) := by
  intro ℓ c
  have hc0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ haa]; nlinarith [sq_nonneg cK])
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hlog : ∀ n, Real.log (cK * Nf n) = Real.log cK + L n := fun n => by
    rw [Real.log_mul hcK.ne' (hNf n).ne', hLN n]
  -- `log((a + K'²)/a) ≤ c + 2L` once `N ≥ 1`
  have hX : ∀ n, 1 ≤ L n → 0 ≤ Real.log ((aa + (cK * Nf n) ^ 2) / aa) ∧
      Real.log ((aa + (cK * Nf n) ^ 2) / aa) ≤ c + 2 * L n := fun n hL1 => by
    have hN1 : 1 ≤ Nf n := by
      by_contra hlt; push Not at hlt
      have := Real.log_neg (hNf n) hlt
      rw [← hLN n] at this; linarith
    have hp : 0 < (aa + (cK * Nf n) ^ 2) / aa := by positivity
    refine ⟨Real.log_nonneg (by rw [le_div_iff₀ haa]; nlinarith [sq_nonneg (cK * Nf n)]), ?_⟩
    have hle : (aa + (cK * Nf n) ^ 2) / aa ≤ (aa + cK ^ 2) / aa * Nf n ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right haa]
      have : 1 ≤ Nf n ^ 2 := one_le_pow₀ hN1
      nlinarith
    calc Real.log ((aa + (cK * Nf n) ^ 2) / aa) ≤ Real.log ((aa + cK ^ 2) / aa * Nf n ^ 2) :=
          Real.log_le_log hp hle
      _ = c + 2 * L n := by
          rw [Real.log_mul (by positivity) (by have := hNf n; positivity), Real.log_pow, hLN n]; push_cast; ring
  refine ⟨fun n => ?_, fun n => ?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, div_self (hNf n).ne', mul_one]
  · rw [hlog n, show L n - (Real.log cK + L n) = -Real.log cK by ring, mul_neg, abs_neg, abs_mul, abs_two]
  · filter_upwards [hLT.eventually_ge_atTop 1] with n hL1
    have hL0 : 0 < L n := by linarith
    obtain ⟨h0, h1⟩ := hX n hL1
    calc 2 / L n * Real.log ((aa + (cK * Nf n) ^ 2) / aa) ≤ 2 / L n * (c + 2 * L n) := by gcongr
      _ = 2 * c / L n + 4 := by field_simp; ring
      _ ≤ 2 * c + 4 := by
          have : 2 * c / L n ≤ 2 * c := div_le_self (by positivity) hL1
          linarith
  · filter_upwards [hLT.eventually_ge_atTop 1] with n hL1
    have hL0 : 0 < L n := by linarith
    rw [hlog n]
    have hY : 1 + Real.log 3 + (Real.log cK + L n) + ℓ ≤ (1 + Real.log 3 + 2 * ℓ) + L n := by
      have := neg_abs_le (Real.log cK); have := le_abs_self (Real.log cK); simp only [ℓ] at *; linarith
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hZ : 0 ≤ 1 + Real.log 3 + 2 * ℓ := by positivity
    calc Ca * (2 / L n) * (1 + Real.log 3 + (Real.log cK + L n) + ℓ)
        ≤ Ca * (2 / L n) * ((1 + Real.log 3 + 2 * ℓ) + L n) := by gcongr
      _ = Ca * (2 * (1 + Real.log 3 + 2 * ℓ) / L n + 2) := by field_simp
      _ ≤ Ca * (2 * (1 + Real.log 3 + 2 * ℓ) + 2) := by
          gcongr
          exact div_le_self (by positivity) hL1
  · filter_upwards [hLT.eventually_ge_atTop 1] with n hL1
    have hL0 : 0 < L n := by linarith
    obtain ⟨h0, h1⟩ := hX n hL1
    have hsplit : Real.log (aa + (cK * Nf n) ^ 2) = Real.log aa + Real.log ((aa + (cK * Nf n) ^ 2) / aa) := by
      rw [Real.log_div (by positivity) haa.ne']; ring
    have hab : |Real.log (aa + (cK * Nf n) ^ 2)| ≤ |Real.log aa| + (c + 2 * L n) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h0]; linarith
    have hW : 2 * |L n| + |Real.log aa| + |Real.log (aa + (cK * Nf n) ^ 2)| ≤
        (2 * |Real.log aa| + c) + 4 * L n := by
      rw [abs_of_pos hL0]; linarith
    have hV : 0 ≤ 2 * |Real.log aa| + c := by positivity
    calc 2 / L n * (2 * |L n| + |Real.log aa| + |Real.log (aa + (cK * Nf n) ^ 2)|)
        ≤ 2 / L n * ((2 * |Real.log aa| + c) + 4 * L n) := by gcongr
      _ = 2 * (2 * |Real.log aa| + c) / L n + 8 := by field_simp; ring
      _ ≤ 2 * (2 * |Real.log aa| + c) + 8 := by
          have : 2 * (2 * |Real.log aa| + c) / L n ≤ 2 * (2 * |Real.log aa| + c) := div_le_self (by positivity) hL1
          linarith
      _ = 8 + 4 * |Real.log aa| + 2 * c := by ring


/-- **The noise-remainder scale**: with `N = max(N_K, 1)`, `K → ∞`, `d < 2β₀`, `θ = N^{−(2β₀−d)/4}` and `K' = c_KN`:
`θ > 0`, `θ → 0`, `K'^d/(θ²K) → 0` (the conditions `hθ0`, `hθ`, `hεK`), and `K' → ∞`. -/
theorem aff_theta_props {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (hdβ : (d : ℝ) < 2 * β0) {cK : ℝ}
    (hcK : 0 < cK) :
    (∀ n, 0 < max (noiseFreq β0 (K n)) 1 ^ (-((2 * β0 - d) / 4))) ∧
      Tendsto (fun n => max (noiseFreq β0 (K n)) 1 ^ (-((2 * β0 - d) / 4))) atTop (𝓝 0) ∧
      Tendsto (fun n => (cK * max (noiseFreq β0 (K n)) 1) ^ d /
        ((max (noiseFreq β0 (K n)) 1 ^ (-((2 * β0 - d) / 4))) ^ 2 * (K n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n => cK * max (noiseFreq β0 (K n)) 1) atTop atTop := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hβ0 : 0 < β0 := by linarith
  set Nf : ℕ → ℝ := fun n => max (noiseFreq β0 (K n)) 1
  have hNf1 : ∀ n, 1 ≤ Nf n := fun n => le_max_right _ _
  have hNf0 : ∀ n, 0 < Nf n := fun n => lt_of_lt_of_le one_pos (hNf1 n)
  have hNK : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * β0))).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hNT : Tendsto Nf atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hNK
  set γ : ℝ := (2 * β0 - d) / 4
  have hγ : 0 < γ := by simp only [γ]; linarith
  refine ⟨fun n => Real.rpow_pos_of_pos (hNf0 n) _, (tendsto_rpow_neg_atTop hγ).comp hNT, ?_,
    Tendsto.const_mul_atTop hcK hNT⟩
  have hlim : Tendsto (fun n => cK ^ d * Nf n ^ (-(2 * γ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 * γ)).comp hNT).const_mul (cK ^ d)
  refine hlim.congr' ?_
  filter_upwards [hK.eventually_ge_atTop 1] with n hK1
  have hK1' : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
  have hN : Nf n = (K n : ℝ) ^ (1 / (2 * β0)) := by
    simp only [Nf, noiseFreq]
    exact max_eq_left (Real.one_le_rpow hK1' (by positivity))
  have hKN : (K n : ℝ) = Nf n ^ (2 * β0) := by
    rw [hN, ← Real.rpow_mul (by positivity), show 1 / (2 * β0) * (2 * β0) = 1 by field_simp, Real.rpow_one]
  have hP := hNf0 n
  have e1 : (Nf n ^ (-γ)) ^ 2 = Nf n ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]; push_cast; ring_nf
  have e2 : Nf n ^ d = Nf n ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
  rw [mul_pow, e1, hKN, e2, mul_div_assoc]
  congr 1
  rw [← Real.rpow_add hP, ← Real.rpow_sub hP]
  congr 1
  simp only [γ]; ring


/-- **The band radius `ρ = K'^{1/2}`**: `ρ → ∞`, `ρ ≤ K'` eventually, and the band ratio
`ρ^d(1 + log K' + log(1+ρ))²/K'^d → 0` (the conditions `hρT`, `hρK`, `hρr`). -/
theorem aff_rho_props (hd : 1 ≤ d) {Kp : ℕ → ℝ} (hKpT : Tendsto Kp atTop atTop) :
    Tendsto (fun n => Kp n ^ (1 / 2 : ℝ)) atTop atTop ∧ (∀ᶠ n in atTop, Kp n ^ (1 / 2 : ℝ) ≤ Kp n) ∧
      Tendsto (fun n => (Kp n ^ (1 / 2 : ℝ)) ^ d *
        (1 + Real.log (Kp n) + Real.log (1 + Kp n ^ (1 / 2 : ℝ))) ^ 2 / Kp n ^ d) atTop (𝓝 0) := by
  refine ⟨(tendsto_rpow_atTop (by norm_num)).comp hKpT, ?_, ?_⟩
  · filter_upwards [hKpT.eventually_ge_atTop 1] with n hn
    calc Kp n ^ (1 / 2 : ℝ) ≤ Kp n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = Kp n := Real.rpow_one _
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set g : ℝ → ℝ := fun x => (x ^ (1 / 2 : ℝ)) ^ d * (1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ))) ^ 2 / x ^ d
  have hup : Tendsto (fun x : ℝ => 4 * ((1 + Real.log 3 + Real.log x) ^ 2 * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_logsq_rpow_neg_half.const_mul 4
  have hg : Tendsto g atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have : 0 < x := by linarith
      simp only [g]; positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : 0 < x := by linarith
      have hs : x ^ (1 / 2 : ℝ) ≤ x := by
        calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
          _ = x := Real.rpow_one _
      have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
      have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
      have hl1 : Real.log (1 + x ^ (1 / 2 : ℝ)) ≤ Real.log 2 + Real.log x := by
        rw [← Real.log_mul (by norm_num) hx0.ne']
        exact Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log (1 + x ^ (1 / 2 : ℝ)) := Real.log_nonneg (by linarith)
      have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hB : (1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ))) ^ 2 ≤ 4 * (1 + Real.log 3 + Real.log x) ^ 2 := by
        have h1 : 1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ)) ≤ 2 * (1 + Real.log 3 + Real.log x) := by linarith
        have h0 : 0 ≤ 1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ)) := by linarith
        calc (1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ))) ^ 2 ≤ (2 * (1 + Real.log 3 + Real.log x)) ^ 2 :=
              pow_le_pow_left₀ h0 h1 2
          _ = 4 * (1 + Real.log 3 + Real.log x) ^ 2 := by ring
      have hP : (x ^ (1 / 2 : ℝ)) ^ d / x ^ d = x ^ (-((d : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x d, ← Real.rpow_sub hx0]
        congr 1; ring
      have hP2 : x ^ (-((d : ℝ) / 2)) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have hq : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
      calc g x = (x ^ (1 / 2 : ℝ)) ^ d / x ^ d * (1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ))) ^ 2 := by
            simp only [g]; ring
        _ = x ^ (-((d : ℝ) / 2)) * (1 + Real.log x + Real.log (1 + x ^ (1 / 2 : ℝ))) ^ 2 := by rw [hP]
        _ ≤ x ^ (-(1 / 2 : ℝ)) * (4 * (1 + Real.log 3 + Real.log x) ^ 2) :=
            mul_le_mul hP2 hB (sq_nonneg _) hq
        _ = 4 * ((1 + Real.log 3 + Real.log x) ^ 2 * x ^ (-(1 / 2 : ℝ))) := by ring
  exact hg.comp hKpT


/-- **The fill scale `h = C_h max(K,1)^{−1/d}` and `K' = c_KN`**: `h > 0`, `h → 0`, the fill-distance hypothesis in
the form of `affFamilyK_nlbeta_c_box_design`, `K' ≤ h^{−(1−a)}` when `a = closeExp d m < 1 − d/(2β₀)`, and
`h^d(1+K')^{2β₀} ≤ C_h^d(1+c_K)^{2β₀}` (the conditions `hh`, `hh0`, `hfillh`, `hKp`, `hKpN`). -/
theorem aff_fill_props (hd : 1 ≤ d) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (hβ0 : 0 < β0) {Ch cK : ℝ}
    (hCh : 0 < Ch) (hcK : 0 < cK) {m : ℕ} (hm : closeExp d m < 1 - d / (2 * β0)) :
    (∀ n, 0 < Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ∧
      Tendsto (fun n => Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) = Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ∧
      (∀ᶠ n in atTop, cK * max (noiseFreq β0 (K n)) 1 ≤
        (Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ^ (-(1 - closeExp d m))) ∧
      (∀ᶠ n in atTop, (Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ^ d *
        (1 + cK * max (noiseFreq β0 (K n)) 1) ^ (2 * β0) ≤ Ch ^ d * (1 + cK) ^ (2 * β0)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set k : ℕ → ℝ := fun n => max (K n : ℝ) 1
  have hk1 : ∀ n, 1 ≤ k n := fun n => le_max_right _ _
  have hk0 : ∀ n, 0 < k n := fun n => lt_of_lt_of_le one_pos (hk1 n)
  have hkT : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  set a := closeExp d m
  have ha0 : 0 ≤ a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 := by
    have : 0 < d / (2 * β0) := by positivity
    linarith
  -- the eventual identities `N = k^{1/(2β₀)}`
  have hNk : ∀ n, 1 ≤ K n → max (noiseFreq β0 (K n)) 1 = k n ^ (1 / (2 * β0)) := fun n hn => by
    have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hn
    have hkK : k n = K n := max_eq_left hK1
    rw [hkK]
    exact max_eq_left (Real.one_le_rpow hK1 (by positivity))
  set e1 : ℝ := 1 / (2 * β0)
  set e2 : ℝ := (1 - a) / d
  have he : e1 < e2 := by
    simp only [e1, e2]
    rw [div_lt_div_iff₀ (by positivity) hd0]
    have h1 : d / (2 * β0) < 1 - a := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hgrow : Tendsto (fun n => k n ^ (e2 - e1)) atTop atTop := (tendsto_rpow_atTop (by linarith)).comp hkT
  refine ⟨fun n => mul_pos hCh (Real.rpow_pos_of_pos (hk0 n) _), ?_, ?_, ?_, ?_⟩
  · simpa using ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hkT).const_mul Ch
  · filter_upwards [hK.eventually_ge_atTop 1] with n hn
    have hK1 : (1 : ℝ) ≤ K n := by exact_mod_cast hn
    simp only [max_eq_left hK1]
  · filter_upwards [hK.eventually_ge_atTop 1, hgrow.eventually_ge_atTop (cK * Ch ^ (1 - a))] with n hn hg
    have hkn := hk0 n
    rw [hNk n hn]
    have hrw : (Ch * k n ^ (-(1 / (d : ℝ)))) ^ (-(1 - a)) = Ch ^ (-(1 - a)) * k n ^ e2 := by
      rw [Real.mul_rpow hCh.le (by positivity), ← Real.rpow_mul hkn.le]
      congr 2; simp only [e2]; field_simp
    rw [hrw]
    have hsplit : k n ^ e2 = k n ^ (e2 - e1) * k n ^ e1 := by
      rw [← Real.rpow_add hkn]; ring_nf
    rw [hsplit]
    have hC : 0 < Ch ^ (-(1 - a)) := Real.rpow_pos_of_pos hCh _
    have hC' : Ch ^ (-(1 - a)) * Ch ^ (1 - a) = 1 := by
      rw [← Real.rpow_add hCh]; simp
    have hke : 0 < k n ^ e1 := Real.rpow_pos_of_pos hkn _
    calc cK * k n ^ e1 = Ch ^ (-(1 - a)) * (cK * Ch ^ (1 - a)) * k n ^ e1 := by
          rw [show Ch ^ (-(1 - a)) * (cK * Ch ^ (1 - a)) = cK * (Ch ^ (-(1 - a)) * Ch ^ (1 - a)) by ring, hC',
            mul_one]
      _ ≤ Ch ^ (-(1 - a)) * k n ^ (e2 - e1) * k n ^ e1 := by gcongr
      _ = _ := by ring
  · filter_upwards [hK.eventually_ge_atTop 1] with n hn
    have hkn := hk0 n
    rw [hNk n hn]
    have h1 : (Ch * k n ^ (-(1 / (d : ℝ)))) ^ d = Ch ^ d * (k n)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (k n ^ _), ← Real.rpow_mul hkn.le,
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    have h2 : (1 + cK * k n ^ e1) ^ (2 * β0) ≤ (1 + cK) ^ (2 * β0) * k n := by
      have hke : 1 ≤ k n ^ e1 := Real.one_le_rpow (hk1 n) (by positivity)
      have hle : 1 + cK * k n ^ e1 ≤ (1 + cK) * k n ^ e1 := by nlinarith
      calc (1 + cK * k n ^ e1) ^ (2 * β0) ≤ ((1 + cK) * k n ^ e1) ^ (2 * β0) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (1 + cK) ^ (2 * β0) * k n := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hkn.le,
              show e1 * (2 * β0) = 1 by simp only [e1]; field_simp, Real.rpow_one]
    rw [h1]
    calc Ch ^ d * (k n)⁻¹ * (1 + cK * k n ^ e1) ^ (2 * β0) ≤ Ch ^ d * (k n)⁻¹ * ((1 + cK) ^ (2 * β0) * k n) := by
          gcongr
      _ = Ch ^ d * (1 + cK) ^ (2 * β0) := by field_simp


/-- An order `m` for Construction 2: `d ≤ m`, `2β₀ < 2m + 2` and `closeExp d m < 1 − d/(2β₀)`. -/
lemma exists_closeExp_order (hd : 1 ≤ d) (hdβ : (d : ℝ) < 2 * β0) :
    ∃ m : ℕ, d ≤ m ∧ 2 * β0 < 2 * (m : ℝ) + 2 ∧ closeExp d m < 1 - d / (2 * β0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by linarith
  set δ : ℝ := 1 - d / (2 * β0)
  have hδ : 0 < δ := by
    simp only [δ]; rw [sub_pos, div_lt_one (by positivity)]; exact hdβ
  refine ⟨max d (⌈β0⌉₊ + ⌈2 * d / δ⌉₊), le_max_left _ _, ?_, ?_⟩
  · have h1 : β0 ≤ ⌈β0⌉₊ := Nat.le_ceil β0
    have h2 : ((⌈β0⌉₊ : ℕ) : ℝ) ≤ ((max d (⌈β0⌉₊ + ⌈2 * d / δ⌉₊) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ _).trans (le_max_right _ _)
    linarith
  · have h1 : 2 * d / δ ≤ ⌈2 * d / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * d / δ⌉₊ : ℕ) : ℝ) ≤ ((max d (⌈β0⌉₊ + ⌈2 * d / δ⌉₊) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_left _ _).trans (le_max_right _ _)
    unfold closeExp
    rw [div_lt_iff₀ (by positivity)]
    have h3 : 2 * (d : ℝ) < δ * (2 * d / δ + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
    have h4 : δ * (2 * d / δ + 1) ≤ δ * (((max d (⌈β0⌉₊ + ⌈2 * d / δ⌉₊) : ℕ) : ℝ) + 1 + d) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith


set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` fully discharged**: the sequences are
`N = max(N_K, 1)`, `K' = N`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `h = C_h max(K,1)^{−1/d}`, `α = (2β₀−d)/4`,
and an order `m` with `d ≤ m`, `2β₀ < 2m + 2`, `closeExp d m < 1 − d/(2β₀)` (`exists_closeExp_order`). Still named:
`hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_htr (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
  have hfillh : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hfeq] with n hn he y hy
    obtain ⟨i, hi⟩ := hn y hy
    exact ⟨i, hi.trans_eq he⟩
  have hα : 0 < (2 * β0 - d) / 4 := by linarith
  have hβα : (d : ℝ) < 2 * (β0 - (2 * β0 - d) / 4) := by linarith
  exact affFamilyK_nlbeta_c_box_design' a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm _ hh hh0 hfillh _ hKp hKpT hKpN _ hρT hρK hρr hα hβα
    _ hθ hθ0 (Eventually.of_forall hΛ₁) (Eventually.of_forall hΛb) hS1 hS2 hS3 one_pos
    (Eventually.of_forall fun n => le_rfl) hεK hd3 hfarC hfar hb hdes

end MLEJets.NlBetaW
