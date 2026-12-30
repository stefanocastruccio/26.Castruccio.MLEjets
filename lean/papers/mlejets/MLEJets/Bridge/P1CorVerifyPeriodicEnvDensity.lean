import MLEJets.Bridge.P1CorVerifyPeriodicDiagLower

/-!
# `cor:verify`(b), periodic designs, part 64: envelope-weighted densities (errors relative to `m_a`)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-476, the numerator `⟨Sũ_k, ũ_k⟩ =
𝓑'(k) + O(osc_R) + O(τ'_R)`). The library numerator asymptotics `qform_asymp` bound the error by `ηf(k)`, `f` the
dominating density of `g` (`|g| ≤ S_gf`). For the score `g = ∂_af₀ = s_af₀` the right dominating density is the
envelope-weighted `f̃_a = m_af₀` (`|g| ≤ C_ℓm_af₀`), which is again a `DensityRatio` (Peetre: `m_a(ω) ≤
(1+|ω−η|)^{γ_a}m_a(η)`), and `g` varies slowly relative to it (`gv_slow_rel`). So the existing `f`-relative results
applied with `f̃_a` give errors `ηm_a(k)f₀(k)`, the scale of the signal `s_a(k)f₀(k)`: this is the input that makes the
lower half work for `γ_a > 0` (with a uniform `ηf₀(k)` the error swamps the signal `≍ h^{γ_a}f₀(k)` at `|k| ≍ 1/h`).

General (`GaussianLean.Taper` namespace not touched; here `MLEJets.Periodic`):
* **`densityRatio_mul_weight`**: `f` a `DensityRatio (C_f, M_f)`, `W > 0` measurable with
  `W(ω) ≤ C_W(1+|ω−η|)^{M_W}W(η)` ⇒ `Wf` is a `DensityRatio (C_WC_f, M_W+M_f)`;
* `wN_peetre`: `w_γ(|ω|) ≤ (1+|ω−η|)^γw_γ(|η|)`.

Paper-specific (`P1ScoreFamily`):
* **`densityRatio_env`**: `m_af₀` is a `DensityRatio (C₀/c₀, γ_a + s)`;
* `g0R_abs_le_env`: `|∂_af₀| ≤ C_ℓm_af₀`;
* **`g0R_slow_env`**: `|∂_af₀(ζ+k) − ∂_af₀(k)| ≤ εm_a(k)f₀(k)` for `|k| ≥ ρ`, `|ζ| ≤ R` (from `gv_slow_rel`);
* **`qform_asymp_env`**: `|∫∂_af₀|q_k|² − ∂_af₀(k)∫|F|²| ≤ ηm_a(k)f₀(k)` for `|k| ≥ ρ(η)` (`qform_asymp` with `m_af₀`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory GaussianLean.Taper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **A Peetre weight times a density is a density**: `W > 0` measurable with `W(ω) ≤ C_W(1+|ω−η|)^{M_W}W(η)`,
`M_W ≥ 0`, and `f` a `DensityRatio (C_f, M_f)` give `DensityRatio (Wf) (C_WC_f) (M_W + M_f)`. -/
theorem densityRatio_mul_weight {f W : V → ℝ} {Cf Mf CW MW : ℝ} (hf : DensityRatio f Cf Mf)
    (hWpos : ∀ ω, 0 < W ω) (hWm : Measurable W) (hMW : 0 ≤ MW)
    (hW : ∀ ω η, W ω ≤ CW * (1 + ‖ω - η‖) ^ MW * W η) :
    DensityRatio (fun ω => W ω * f ω) (CW * Cf) (MW + Mf) where
  pos ω := mul_pos (hWpos ω) (hf.pos ω)
  meas := hWm.mul hf.meas
  Mf_nonneg := add_nonneg hMW hf.Mf_nonneg
  ratio ω η := by
    have h1 := hW ω η
    have h2 := hf.ratio ω η
    have hb : 0 < 1 + ‖ω - η‖ := one_add_norm_pos _
    have e : (1 + ‖ω - η‖) ^ (MW + Mf) = (1 + ‖ω - η‖) ^ MW * (1 + ‖ω - η‖) ^ Mf := Real.rpow_add hb _ _
    rw [e]
    have hf0 := (hf.pos ω).le
    have hW0 := (hWpos η).le
    calc W ω * f ω ≤ (CW * (1 + ‖ω - η‖) ^ MW * W η) * (Cf * (1 + ‖ω - η‖) ^ Mf * f η) :=
          mul_le_mul h1 h2 hf0 (by
            have := hWpos ω
            linarith)
      _ = _ := by ring

end MLEJets.Periodic

namespace MLEJets.Bridge

/-- **Peetre for the envelope**: `w_γ(|ω|) ≤ (1+|ω−η|)^γw_γ(|η|)` (`γ ≥ 0`). -/
lemma wN_peetre {F : Type*} [SeminormedAddCommGroup F] {γ : ℝ} (hγ : 0 ≤ γ) (ω η : F) :
    wN γ ‖ω‖ ≤ (1 + ‖ω - η‖) ^ γ * wN γ ‖η‖ := by
  unfold wN
  rw [abs_norm, abs_norm]
  have ha : 0 < 1 + ‖ω‖ := by positivity
  have hb : 0 < 1 + ‖η‖ := by positivity
  have hc : 0 < 1 + ‖ω - η‖ := by positivity
  have hle : 1 + ‖η‖ ≤ (1 + ‖ω - η‖) * (1 + ‖ω‖) := by
    have := norm_sub_norm_le η ω
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg (ω - η), norm_nonneg ω]
  have h1 : (1 + ‖η‖) ^ γ ≤ ((1 + ‖ω - η‖) * (1 + ‖ω‖)) ^ γ := Real.rpow_le_rpow hb.le hle hγ
  rw [Real.mul_rpow hc.le ha.le] at h1
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  have hA : 0 < (1 + ‖ω‖) ^ γ := Real.rpow_pos_of_pos ha γ
  have hB : 0 < (1 + ‖η‖) ^ γ := Real.rpow_pos_of_pos hb γ
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hA hB]
  linarith

end MLEJets.Bridge

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory GaussianLean GaussianLean.Taper MLEJets.Periodic

variable {d : ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The envelope-weighted density `m_af₀` is a `DensityRatio`** with constants `(C₀/c₀, γ_a + s)`. -/
theorem densityRatio_env (a : Fin q) :
    DensityRatio (fun x : E => wN (P.γ a) ‖x‖ * P.f0R (WithLp.ofLp x)) (1 * (P.C0 / P.c0)) (P.γ a + P.s) :=
  densityRatio_mul_weight P.densityRatio_f0R (fun ω => by unfold wN; positivity)
    (by
      have : Continuous fun x : E => wN (P.γ a) ‖x‖ := by
        unfold wN
        exact Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)
      exact this.measurable)
    (P.γ_nonneg a) fun ω η => by rw [one_mul]; exact wN_peetre (P.γ_nonneg a) ω η

/-- `|∂_af₀| ≤ C_ℓm_af₀`. -/
lemma g0R_abs_le_env (a : Fin q) (x : E) :
    |P.g0R a (WithLp.ofLp x)| ≤ P.Cℓ * (wN (P.γ a) ‖x‖ * P.f0R (WithLp.ofLp x)) := by
  rw [g0R, WithLp.toLp_ofLp, abs_mul, abs_of_pos (P.f0R_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.sc_abs_le a x) (P.f0R_pos _).le

lemma gv_single (a : Fin q) (ξ : Fin d → ℝ) : P.gv (Pi.single a 1) ξ = P.g0R a ξ := by
  simp [gv, Pi.single_apply]

lemma mbar_single (a : Fin q) (ξ : Fin d → ℝ) :
    P.mbar (Pi.single a 1) ξ = wN (P.γ a) ‖(WithLp.toLp 2 ξ : E)‖ := by
  unfold mbar
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **Relative slow variation of `∂_af₀`** w.r.t. `m_af₀` (from `gv_slow_rel` at `v = e_a`). -/
theorem g0R_slow_env
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (a : Fin q) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |P.g0R a (WithLp.ofLp (ζ + k)) - P.g0R a (WithLp.ofLp k)| ≤
        ε * (wN (P.γ a) ‖k‖ * P.f0R (WithLp.ofLp k)) := by
  intro R ε hε
  obtain ⟨ρ, hρ⟩ := P.gv_slow_rel hslow hsoscR (Pi.single a 1) R ε hε
  refine ⟨ρ, fun k ζ hk hζ => ?_⟩
  have := hρ k ζ hk hζ
  rw [P.gv_single, P.gv_single, P.mbar_single, WithLp.toLp_ofLp] at this
  linarith

/-- **Numerator asymptotics relative to the envelope**: for every `η > 0` there is `ρ` with
`|∫∂_af₀|F(·−k)|² − ∂_af₀(k)∫|F|²| ≤ ηm_a(k)f₀(k)` for `|k| ≥ ρ` (`qform_asymp` with the density `m_af₀`). -/
theorem qform_asymp_env
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (a : Fin q)
    {F : E → ℂ} (hF : GaussianLean.Taper.RapidDecay F) (hc : Continuous F) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ k : E, ρ ≤ ‖k‖ →
      |qnorm (fun x : E => P.g0R a (WithLp.ofLp x)) F k - P.g0R a (WithLp.ofLp k) * ∫ ζ, ‖F ζ‖ ^ 2| ≤
        η * (wN (P.γ a) ‖k‖ * P.f0R (WithLp.ofLp k)) :=
  qform_asymp (P.densityRatio_env a) ((P.measurable_g0R a).comp (PiLp.continuous_ofLp 2 _).measurable)
    P.Cℓ_nonneg (P.g0R_abs_le_env a) (P.g0R_slow_env hslow hsoscR a) hF hc

end MLEJets.Bridge.P1ScoreFamily
