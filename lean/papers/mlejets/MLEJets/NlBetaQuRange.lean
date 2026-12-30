import MLEJets.NlBetaNoiseless
import MLEJets.Bridge.P1L2VerifyLink

/-!
# `prop:qumle`, near region: the range clause of the truncated `thm:lk-verify` for the noiseless β-model

Paper: `supp/part1.tex` l.661-667 (proof of `prop:qumle`, *Near region*: "on `|ω| ≤ A_n` the ratio `f_{ϑ,η₀}/f₀`
is bounded above and below uniformly over the near region"), `supp/part2.tex` l.537-545 (centred coordinates).

For the noiseless model in centred coordinates (`p1CovC`, `ϑ(n,u) = ϑ₀ + uncentreCLM_{Lₙ}(Δₙu)`) on a truncation
band `|ω| ≤ Aₙ`:

* **`nlbeta_logratio_band`**: `|ℓ_{ϑ(n,u),η₀}(ω) − ℓ_{ϑ₀,η₀}(ω)| ≤ ε` eventually, uniformly over `|u| ≤ T` and
  `|ω| ≤ Aₙ`, provided `Δₙₐ → 0`, `Δₙ_β Lₙ → 0` and `Δₙₐ log(1+Aₙ) → 0` for `a ≠ τ`. The proof is the mean value
  theorem along the segment `ϑ₀ + tδ`, with the **exact** `τ`-score `∂_τℓ = 1` (so the large shift `2LₙΔ_βu_β` of the
  `τ` coordinate costs only `|Δ_βLₙ|`, not `|Δ_βLₙ|·log Aₙ`) and the logarithmic score envelope of `locDom` for the
  other coordinates.
* **`nlbeta_range_band`**: hence `e⁻¹ ≤ 1 + r_{u,η₀}(ω) ≤ e` there (the `hrange` input of `lk_verify_truncated`,
  with `c = e⁻¹`, `C = e`, at the nuisance value `η₀`).
* **`nlbeta_range_band_norming`**: the rate conditions hold for the β and τ coordinates when `Δ` is any norming with
  `Δ_β(1 + A log Kₙ) → 0` for every `A` (as given by `nlbetaN_norming`), `|Lₙ − log Kₙ/d| ≤ B_L` and the band
  `Aₙ = Kₙ^{A₀}`.

* `cptN_near`: `ϑ(n,u) → ϑ₀` uniformly on `|u| ≤ T`; `cclm_single`, `DrC_single`: `∂_{u_a}r =
  (f_ϑ/f₀)Δₐ(Dℓ_ϑ(eₐ) + [a=β]2Lₙ)`.
* **`nlbeta_dr_band`**, **`nlbeta_d2r_band`**: the first- and second-order symbol bounds of (V2) on the band with the
  centred envelopes `menvC` (`1`, `1 + |log(1+|ω|) − Lₙ|`, `w_j`), from `ass:F`(i)–(ii) on a neighbourhood of `ϑ₀`
  at `η₀` (stated as hypotheses `hFβ`, `hFj`, `hD2`, `hF2`; `NlBetaFamily` itself has only first derivatives and
  the score bound at `ϑ₀`). `D2rC`, `hasFDerivAt_DrC`: the second derivative of `r`.
* **`nlbeta_V2_band`**: the above packaged in the shape of the `hV2`/`hrange` inputs of `lk_verify_truncated`.

Not done: the remaining inputs of the truncated `thm:lk-verify` (they are stated for a finite representation
`FinRep`, which `P1CovData` is not; an `L²`-route truncated version is not in the library), the nuisance directions
(`η ≠ η₀`), (K) and the far region.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma cclm_coord (L : ℝ) (δ u : Fin q → ℝ) (a : Fin q) :
    P.cclm L δ u a = δ a * u a + if a = P.iτ then 2 * L * (δ P.iβ * u P.iβ) else 0 := by
  rw [cclm_apply, cmap, uncentreCLM_apply]
  by_cases h : a = P.iτ
  · subst h; simp
  · simp [h]

lemma Dℓ_apply_sum (θ : Fin q → ℝ) (η : P2Vec r) (ω : E) (v : Fin q → ℝ) :
    P.Dℓ θ η ω v = ∑ a, v a * P.Dℓ θ η ω (Pi.single a 1) := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; simp [map_smul]

/-- **Log-ratio on the truncation band**: the mean value theorem along `ϑ₀ + tδ`, with the exact `τ`-score. -/
theorem nlbeta_logratio_band (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hlog : ∀ a, a ≠ P.iτ → Tendsto (fun n => Δ n a * Real.log (1 + Atr n)) atTop (𝓝 0))
    (T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ ω : E, ‖ω‖ ≤ Atr n →
      |P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω| ≤ ε := by
  classical
  obtain ⟨ε₀, hε₀, K, s', -, hK⟩ := P.locDom P.ϑ0 P.η0
  set T' := max T 0
  -- the quantity controlling `‖δ‖`
  set S : ℕ → ℝ := fun n => T' * (∑ a, |Δ n a| + 2 * |Δ n P.iβ * L n|)
  -- the quantity controlling the log ratio
  set G : ℕ → ℝ := fun n => T' * (|Δ n P.iτ| + 2 * |Δ n P.iβ * L n|) +
    ∑ a ∈ Finset.univ.erase P.iτ, (T' * |Δ n a| * |K| * 1 + T' * |K| * |Δ n a * Real.log (1 + Atr n)|)
  have hS : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, |Δ n a| + 2 * |Δ n P.iβ * L n|) atTop (𝓝 (∑ _a : Fin q, |(0:ℝ)| +
        2 * |(0:ℝ)|)) :=
      (tendsto_finsetSum _ fun a _ => (hΔ a).abs).add (hβL.abs.const_mul 2)
    simpa [S] using h1.const_mul T'
  have hG : Tendsto G atTop (𝓝 0) := by
    have h1 := ((((hΔ P.iτ).abs).add (hβL.abs.const_mul 2)).const_mul T')
    have h2 : Tendsto (fun n => ∑ a ∈ Finset.univ.erase P.iτ, T' * |Δ n a| * |K| * 1) atTop
        (𝓝 (∑ a ∈ Finset.univ.erase P.iτ, T' * |(0:ℝ)| * |K| * 1)) :=
      tendsto_finsetSum _ fun a _ => (((hΔ a).abs.const_mul T').mul_const _).mul_const _
    have h3 : Tendsto (fun n => ∑ a ∈ Finset.univ.erase P.iτ, T' * |K| * |Δ n a * Real.log (1 + Atr n)|)
        atTop (𝓝 (∑ a ∈ Finset.univ.erase P.iτ, T' * |K| * |(0:ℝ)|)) :=
      tendsto_finsetSum _ fun a ha => ((hlog a (Finset.ne_of_mem_erase ha)).abs.const_mul _)
    have h4 : G = fun n => T' * (|Δ n P.iτ| + 2 * |Δ n P.iβ * L n|) +
        (∑ a ∈ Finset.univ.erase P.iτ, T' * |Δ n a| * |K| * 1 +
          ∑ a ∈ Finset.univ.erase P.iτ, T' * |K| * |Δ n a * Real.log (1 + Atr n)|) := by
      funext n; simp only [G, Finset.sum_add_distrib]
    rw [h4]
    simpa using h1.add (h2.add h3)
  filter_upwards [hS.eventually (gt_mem_nhds hε₀), hG.eventually (ge_mem_nhds hε)] with n hSn hGn
  intro u hu ω hω
  set δ := P.cclm (L n) (Δ n) u
  have huT : ∀ a, |u a| ≤ T' := fun a =>
    ((norm_le_pi_norm u a).trans hu).trans (le_max_left _ _) |>.trans' (le_of_eq (Real.norm_eq_abs _).symm)
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hδa : ∀ a, |δ a| ≤ T' * |Δ n a| + if a = P.iτ then 2 * T' * |Δ n P.iβ * L n| else 0 := by
    intro a
    have hc := P.cclm_coord (L n) (Δ n) u a
    rw [show δ a = _ from hc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (huT a) (abs_nonneg _)
    · split_ifs
      · rw [show 2 * L n * (Δ n P.iβ * u P.iβ) = 2 * (Δ n P.iβ * L n) * u P.iβ by ring, abs_mul, abs_mul,
          abs_two]
        nlinarith [huT P.iβ, abs_nonneg (Δ n P.iβ * L n), abs_nonneg (u P.iβ)]
      · simp
  -- `‖δ‖ < ε₀`
  have hδn : ‖δ‖ < ε₀ := by
    refine lt_of_le_of_lt ?_ hSn
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    refine (hδa a).trans ?_
    have hsum : |Δ n a| ≤ ∑ b, |Δ n b| :=
      Finset.single_le_sum (f := fun b => |Δ n b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    split_ifs <;> simp only [S] <;> nlinarith [abs_nonneg (Δ n P.iβ * L n)]
  -- the path
  set g : ℝ → ℝ := fun t => P.ℓ (P.ϑ0 + t • δ) P.η0 ω
  set g' : ℝ → ℝ := fun t => P.Dℓ (P.ϑ0 + t • δ) P.η0 ω δ
  have hpath : ∀ t ∈ Icc (0:ℝ) 1, P.ϑ0 + t • δ ∈ ball P.ϑ0 ε₀ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖δ‖ ≤ 1 * ‖δ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < ε₀ := by rw [one_mul]; exact hδn
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => P.ϑ0 + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add P.ϑ0
    exact ((P.d1 (P.ϑ0 + t • δ) P.η0 ω).comp_hasDerivAt t hp).hasDerivWithinAt
  have hlogω : Real.log (1 + ‖ω‖) ≤ Real.log (1 + Atr n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖g' t‖ ≤ G n := by
    intro t ht
    have hp := hpath t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    simp only [g']
    rw [Dℓ_apply_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ), P.score_τ, mul_one]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (hδa P.iτ).trans (le_of_eq ?_); simp only [ite_true]; ring
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun a ha => ?_
      have hne := Finset.ne_of_mem_erase ha
      have h1 : |δ a| ≤ T' * |Δ n a| := by simpa [hne] using hδa a
      have h2 : |P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1)| ≤ |K| * (1 + Real.log (1 + Atr n)) :=
        ((hK _ hp ω).2 a).trans (mul_le_mul (le_abs_self K) (by linarith) (by linarith) (abs_nonneg K))
      rw [abs_mul]
      calc |δ a| * |P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1)|
          ≤ (T' * |Δ n a|) * (|K| * (1 + Real.log (1 + Atr n))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = T' * |Δ n a| * |K| * 1 + T' * |K| * (|Δ n a| * Real.log (1 + Atr n)) := by ring
        _ ≤ T' * |Δ n a| * |K| * 1 + T' * |K| * |Δ n a * Real.log (1 + Atr n)| := by
            gcongr
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = P.ℓ (P.cptN L Δ n u) P.η0 ω := by simp [g, cptN, δ]
  have hg0 : g 0 = P.ℓ P.ϑ0 P.η0 ω := by simp [g]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, mul_one] at hmv
  exact hmv.trans hGn

/-- **Range on the truncation band** (`hrange` of `lk_verify_truncated`, `c = e⁻¹`, `C = e`, at `η₀`). -/
theorem nlbeta_range_band (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ)
    (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hlog : ∀ a, a ≠ P.iτ → Tendsto (fun n => Δ n a * Real.log (1 + Atr n)) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ ω : E, ‖ω‖ ≤ Atr n →
      Real.exp (-1) ≤ 1 + (P.p1CovC L K x Δ).rE n u P.η0 ω ∧
      1 + (P.p1CovC L K x Δ).rE n u P.η0 ω ≤ Real.exp 1 := by
  filter_upwards [P.nlbeta_logratio_band L Δ Atr hΔ hβL hlog T 1 one_pos] with n hn u hu ω hω
  have hu' : ‖u‖ ≤ T := by simpa using hu
  have h := hn u hu' ω hω
  have heq : 1 + (P.p1CovC L K x Δ).rE n u P.η0 ω =
      Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) := by
    simp only [Bridge.P1CovData.rE, p1CovC, f0, Real.exp_sub]; ring
  rw [heq]
  rw [abs_le] at h
  exact ⟨Real.exp_le_exp.2 h.1, Real.exp_le_exp.2 h.2⟩

/-- **The rate conditions from the norming** for the τ and β coordinates: if `Δ_β(1 + A log Kₙ) → 0` for every
`A`, `|Lₙ − log Kₙ/d| ≤ B_L` and `Kₙ → ∞`, then `Δ_β Lₙ → 0` and `Δ_β log(1 + Kₙ^{A₀}) → 0` (`A₀ ≥ 0`). -/
theorem nlbeta_range_band_norming (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (δβ : ℕ → ℝ)
    (hδ0 : ∀ n, 0 ≤ δβ n)
    (hnorm : ∀ A : ℝ, Tendsto (fun n => δβ n * (1 + A * Real.log (Kd n))) atTop (𝓝 0))
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    Tendsto (fun n => δβ n * L n) atTop (𝓝 0) ∧
      Tendsto (fun n => δβ n * Real.log (1 + (Kd n : ℝ) ^ A₀)) atTop (𝓝 0) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  have hK1 : ∀ᶠ n in atTop, (1:ℝ) ≤ Kd n := hK.eventually_ge_atTop 1
  have hδ := by simpa using hnorm 0
  -- `|δ L| ≤ δ(BL + log K/d) ≤ max(BL,1/d)·δ(1 + log K)·...`
  have hmain : ∀ B : ℝ, 0 ≤ B → Tendsto (fun n => δβ n * (B * (1 + Real.log (Kd n)))) atTop (𝓝 0) := by
    intro B hB
    have := (hnorm 1).const_mul B
    simp only [mul_zero, one_mul] at this
    refine this.congr fun n => by ring
  constructor
  · refine squeeze_zero_norm' ?_ (hmain (BL + 1 / d + 1) (by positivity))
    filter_upwards [hK1] with n hn
    have hlog : 0 ≤ Real.log (Kd n) := Real.log_nonneg hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ0 n)]
    refine mul_le_mul_of_nonneg_left ?_ (hδ0 n)
    have h1 : |L n| ≤ BL + Real.log (Kd n) / d := by
      have := abs_sub_abs_le_abs_sub (L n) (Real.log (Kd n) / d)
      rw [abs_of_nonneg (div_nonneg hlog hd0.le)] at this
      linarith [hL n]
    have h2 : Real.log (Kd n) / d ≤ (1 / d) * Real.log (Kd n) := by rw [div_eq_mul_inv, mul_comm]; simp
    nlinarith [div_nonneg zero_le_one hd0.le]
  · refine squeeze_zero_norm' ?_ (hmain (A₀ + 1) (by positivity))
    filter_upwards [hK1] with n hn
    have hlog : 0 ≤ Real.log (Kd n) := Real.log_nonneg hn
    have hpow : 1 ≤ (Kd n : ℝ) ^ A₀ := Real.one_le_rpow hn hA₀
    have hl0 : 0 ≤ Real.log (1 + (Kd n : ℝ) ^ A₀) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ0 n), abs_of_nonneg hl0]
    refine mul_le_mul_of_nonneg_left ?_ (hδ0 n)
    -- `log(1 + K^A) ≤ log(2K^A) = log 2 + A log K ≤ 1 + A log K`
    have h1 : Real.log (1 + (Kd n : ℝ) ^ A₀) ≤ Real.log (2 * (Kd n : ℝ) ^ A₀) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * (Kd n : ℝ) ^ A₀) = Real.log 2 + A₀ * Real.log (Kd n) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith

/-- `cclm_L(Δ)eₐ = Δₐ(eₐ + [a = β]·2L·e_τ)`. -/
lemma cclm_single (L : ℝ) (δ : Fin q → ℝ) (a : Fin q) :
    P.cclm L δ (Pi.single a 1) =
      δ a • ((Pi.single a 1 : Fin q → ℝ) + (if a = P.iβ then 2 * L else 0) • Pi.single P.iτ 1) := by
  ext b
  rw [P.cclm_coord]
  by_cases hb : b = P.iτ
  · subst hb
    by_cases ha : a = P.iβ
    · subst ha
      have hne : P.iβ ≠ P.iτ := P.τβ.symm
      simp [Pi.single_apply, hne.symm]; ring
    · by_cases haτ : a = P.iτ
      · subst haτ; simp [Pi.single_apply, ha, P.τβ]
      · simp [Pi.single_apply, ha, Ne.symm haτ]
  · by_cases ha : a = P.iβ
    · subst ha; simp [Pi.single_apply, hb]; split_ifs with h <;> simp [h]
    · simp [Pi.single_apply, hb, ha]; split_ifs with h <;> simp [h]

/-- **The centred point stays near the truth**: `ϑ(n,u) → ϑ₀` uniformly on `|u| ≤ T`. -/
theorem cptN_near (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0)) (T ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → P.cptN L Δ n u ∈ ball P.ϑ0 ρ := by
  classical
  set T' := max T 0
  set S : ℕ → ℝ := fun n => T' * (∑ a, |Δ n a| + 2 * |Δ n P.iβ * L n|)
  have hS : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, |Δ n a| + 2 * |Δ n P.iβ * L n|) atTop (𝓝 (∑ _a : Fin q, |(0:ℝ)| +
        2 * |(0:ℝ)|)) :=
      (tendsto_finsetSum _ fun a _ => (hΔ a).abs).add (hβL.abs.const_mul 2)
    simpa [S] using h1.const_mul T'
  filter_upwards [hS.eventually (gt_mem_nhds hρ)] with n hSn u hu
  have huT : ∀ a, |u a| ≤ T' := fun a =>
    ((norm_le_pi_norm u a).trans hu).trans (le_max_left _ _) |>.trans' (le_of_eq (Real.norm_eq_abs _).symm)
  have hT'0 : 0 ≤ T' := le_max_right _ _
  rw [mem_ball, dist_eq_norm, cptN, add_sub_cancel_left]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_) hSn
  rw [Real.norm_eq_abs, P.cclm_coord]
  have hsum : |Δ n a| ≤ ∑ b, |Δ n b| :=
    Finset.single_le_sum (f := fun b => |Δ n b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
  have h1 : |Δ n a * u a| ≤ T' * |Δ n a| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (huT a) (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  split_ifs
  · have h2 : |2 * L n * (Δ n P.iβ * u P.iβ)| ≤ 2 * T' * |Δ n P.iβ * L n| := by
      rw [show 2 * L n * (Δ n P.iβ * u P.iβ) = 2 * (Δ n P.iβ * L n) * u P.iβ by ring, abs_mul, abs_mul,
        abs_two]
      nlinarith [huT P.iβ, abs_nonneg (Δ n P.iβ * L n), abs_nonneg (u P.iβ)]
    simp only [S]; nlinarith [abs_nonneg (Δ n P.iβ * L n)]
  · simp only [abs_zero, add_zero, S]; nlinarith [abs_nonneg (Δ n P.iβ * L n)]

/-- The paper's score envelopes in centred coordinates (`ass:F`(i), `supp/part3.tex` l.321): `1` for `τ^c`,
`1 + |log(1+|ω|) − Lₙ|` for `β`, `w_j` for the other coordinates. -/
def menvC (w : Fin q → E → ℝ) (L : ℕ → ℝ) (n : ℕ) (a : Fin q) (ω : E) : ℝ :=
  if a = P.iτ then 1 else if a = P.iβ then 1 + |Real.log (1 + ‖ω‖) - L n| else w a ω

/-- **(V2), first-order clause, on the truncation band** (`hV2` of `lk_verify_truncated`, first derivatives,
at `η₀`, with `e ≡ 1`): from `ass:F`(i) on a neighbourhood of `ϑ₀` (`|∂_βℓ + 2log(1+|ω|)| ≤ C_F`,
`|∂_jℓ| ≤ C_F w_j`), eventually, for `|u| ≤ T` and `|ω| ≤ Aₙ`,
`|∂_{u_a} r_{u,η₀}(ω)| ≤ e·max(C_F,2)·|Δₙₐ|·m_a(ω)` with the centred envelopes `menvC`. -/
theorem nlbeta_dr_band (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hlog : ∀ a, a ≠ P.iτ → Tendsto (fun n => Δ n a * Real.log (1 + Atr n)) atTop (𝓝 0))
    (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) {ρ CF : ℝ} (hρ : 0 < ρ)
    (hFβ : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ ball P.ϑ0 ρ, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single j 1)| ≤ CF * w j ω)
    (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ ω : E, ‖ω‖ ≤ Atr n → ∀ a,
      |P.DrC L Δ n u P.η0 ω (Pi.single a 1)| ≤
        Real.exp 1 * max CF 2 * (|Δ n a| * P.menvC w L n a ω) := by
  classical
  filter_upwards [P.nlbeta_logratio_band L Δ Atr hΔ hβL hlog T 1 one_pos, P.cptN_near L Δ hΔ hβL T ρ hρ]
    with n hn hnear u hu ω hω a
  have hu' : ‖u‖ ≤ T := by simpa using hu
  have hb := hnear u hu'
  set θ := P.cptN L Δ n u
  have hratio : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω = Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) := by
    rw [Real.exp_sub]; rfl
  have hr1 : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω ≤ Real.exp 1 := by
    rw [hratio]; exact Real.exp_le_exp.2 (abs_le.1 (hn u hu' ω hω)).2
  have hr0 : 0 ≤ Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω := by rw [hratio]; exact (Real.exp_pos _).le
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFβ θ hb 0)
  have hmax : CF ≤ max CF 2 := le_max_left _ _
  have hmax2 : 2 ≤ max CF 2 := le_max_right _ _
  -- the derivative value
  have hval : P.DrC L Δ n u P.η0 ω (Pi.single a 1) = Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω *
      (Δ n a * (P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) := by
    show (Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω) * P.Dℓ θ P.η0 ω (P.cclm (L n) (Δ n) (Pi.single a 1)) = _
    rw [P.cclm_single, map_smul, map_add, map_smul, P.score_τ, smul_eq_mul, smul_eq_mul, mul_one]
  -- the score bound
  have hsc : |P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)| ≤
      max CF 2 * P.menvC w L n a ω := by
    unfold menvC
    by_cases haτ : a = P.iτ
    · subst haτ
      simp only [ite_true, P.τβ, ite_false, add_zero, P.score_τ, abs_one, mul_one]
      linarith
    · by_cases haβ : a = P.iβ
      · subst haβ
        simp only [haτ, ite_false, ite_true]
        have h1 := hFβ θ hb ω
        have h2 : |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * L n| ≤
            |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| +
              2 * |Real.log (1 + ‖ω‖) - L n| := by
          have := abs_add_le (P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
            (-2 * (Real.log (1 + ‖ω‖) - L n))
          rw [abs_mul, show |(-2:ℝ)| = 2 by norm_num] at this
          convert this using 2; ring
        nlinarith [abs_nonneg (Real.log (1 + ‖ω‖) - L n)]
      · simp only [haτ, haβ, ite_false, add_zero]
        exact (hFj θ hb a haτ haβ ω).trans (mul_le_mul_of_nonneg_right hmax (hw0 a ω))
  rw [hval, abs_mul, abs_of_nonneg hr0, abs_mul]
  have hm0 : 0 ≤ max CF 2 * P.menvC w L n a ω :=
    (abs_nonneg _).trans hsc
  calc Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω * (|Δ n a| *
        |P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)|)
      ≤ Real.exp 1 * (|Δ n a| * (max CF 2 * P.menvC w L n a ω)) :=
        mul_le_mul hr1 (mul_le_mul_of_nonneg_left hsc (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
    _ = _ := by ring

/-- The centred score `Dℓ_θ(eₐ) + [a = β]2Lₙ` is bounded by `max(C_F,2)·m_a` near `ϑ₀` (`ass:F`(i)). -/
theorem score_c_bound (L : ℕ → ℝ) (n : ℕ) (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) {ρ CF : ℝ}
    (hFβ : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ ball P.ϑ0 ρ, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single j 1)| ≤ CF * w j ω)
    {θ : Fin q → ℝ} (hb : θ ∈ ball P.ϑ0 ρ) (ω : E) (a : Fin q) :
    |P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)| ≤ max CF 2 * P.menvC w L n a ω := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFβ θ hb 0)
  have hmax : CF ≤ max CF 2 := le_max_left _ _
  have hmax2 : 2 ≤ max CF 2 := le_max_right _ _
  unfold menvC
  by_cases haτ : a = P.iτ
  · subst haτ
    simp only [ite_true, P.τβ, ite_false, add_zero, P.score_τ, abs_one, mul_one]
    linarith
  · by_cases haβ : a = P.iβ
    · subst haβ
      simp only [haτ, ite_false, ite_true]
      have h1 := hFβ θ hb ω
      have h2 : |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * L n| ≤
          |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| +
            2 * |Real.log (1 + ‖ω‖) - L n| := by
        have := abs_add_le (P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
          (-2 * (Real.log (1 + ‖ω‖) - L n))
        rw [abs_mul, show |(-2:ℝ)| = 2 by norm_num] at this
        convert this using 2; ring
      nlinarith [abs_nonneg (Real.log (1 + ‖ω‖) - L n)]
    · simp only [haτ, haβ, ite_false, add_zero]
      exact (hFj θ hb a haτ haβ ω).trans (mul_le_mul_of_nonneg_right hmax (hw0 a ω))

/-- `∂_{u_a}r = (f_ϑ/f₀)·Δₐ(Dℓ_ϑ(eₐ) + [a = β]2Lₙ)` at every `u`. -/
lemma DrC_single (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (ω : E) (a : Fin q) :
    P.DrC L Δ n u P.η0 ω (Pi.single a 1) = Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω *
      (Δ n a * (P.Dℓ (P.cptN L Δ n u) P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) := by
  show (Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω) *
    P.Dℓ (P.cptN L Δ n u) P.η0 ω (P.cclm (L n) (Δ n) (Pi.single a 1)) = _
  rw [P.cclm_single, map_smul, map_add, map_smul, P.score_τ, smul_eq_mul, smul_eq_mul, mul_one]

/-- Second-order envelopes of `ass:F`(ii): `0` for `τ` (`∂_τℓ ≡ 1`), `1` for `β`, `w_j` otherwise. -/
def menv2 (w : Fin q → E → ℝ) (a : Fin q) (ω : E) : ℝ :=
  if a = P.iτ then 0 else if a = P.iβ then 1 else w a ω

lemma menv2_le (w : Fin q → E → ℝ) (L : ℕ → ℝ) (n : ℕ) (a : Fin q) (ω : E) :
    P.menv2 w a ω ≤ P.menvC w L n a ω := by
  unfold menv2 menvC
  split_ifs <;> linarith [abs_nonneg (Real.log (1 + ‖ω‖) - L n)]

lemma menv2_nonneg (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) (a : Fin q) (ω : E) :
    0 ≤ P.menv2 w a ω := by
  unfold menv2; split_ifs <;> simp [hw0]

lemma menvC_nonneg (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) (L : ℕ → ℝ) (n : ℕ) (a : Fin q) (ω : E) :
    0 ≤ P.menvC w L n a ω := (P.menv2_nonneg w hw0 a ω).trans (P.menv2_le w L n a ω)

/-- **The second `u`-derivative of `r`**: `∂_{u_b}∂_{u_a}r = (f_ϑ/f₀)Δₐ D²ℓ_ϑ(eₐ, cclm e_b) +
Δₐ(Dℓ_ϑ(eₐ) + [a=β]2Lₙ)·∂_{u_b}r`. -/
def D2rC (D2ℓ : (Fin q → ℝ) → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (a : Fin q) (u : Fin q → ℝ) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω) / P.f0 ω) •
      (Δ n a • (D2ℓ (P.cptN L Δ n u) ω a).comp (P.cclm (L n) (Δ n))) +
    (Δ n a * (P.Dℓ (P.cptN L Δ n u) P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) •
      P.DrC L Δ n u P.η0 ω

/-- **`D2rC` is the derivative of `u ↦ ∂_{u_a}r`** wherever `ϑ(n,u)` lies in the neighbourhood where `D²ℓ` is the
derivative of the score. -/
theorem hasFDerivAt_DrC (D2ℓ : (Fin q → ℝ) → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) {ρ : ℝ}
    (hD2 : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ ω a) θ)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ)
    (hb : P.cptN L Δ n u ∈ ball P.ϑ0 ρ) (ω : E) (a : Fin q) :
    HasFDerivAt (fun v => P.DrC L Δ n v P.η0 ω (Pi.single a 1)) (P.D2rC D2ℓ L Δ n a u ω) u := by
  have hc : HasFDerivAt (fun u' => P.cptN L Δ n u') (P.cclm (L n) (Δ n)) u := by
    have := (P.cclm (L n) (Δ n)).hasFDerivAt (x := u)
    simpa [cptN] using this.const_add P.ϑ0
  have hr := (P.hasFDerivAt_r L K x Δ n u P.η0 ω).add_const 1
  have hr' : HasFDerivAt (fun v => Real.exp (P.ℓ (P.cptN L Δ n v) P.η0 ω) / P.f0 ω)
      (P.DrC L Δ n u P.η0 ω) u := by
    convert hr using 1; funext v; simp [p1CovC]
  have hs : HasFDerivAt (fun v => Δ n a * (P.Dℓ (P.cptN L Δ n v) P.η0 ω (Pi.single a 1) +
      (if a = P.iβ then 2 * L n else 0))) (Δ n a • (D2ℓ (P.cptN L Δ n u) ω a).comp (P.cclm (L n) (Δ n))) u :=
    (((hD2 _ hb ω a).comp u hc).add_const _).const_mul _
  have hp := hr'.mul hs
  have hfun : (fun v => P.DrC L Δ n v P.η0 ω (Pi.single a 1)) = fun v =>
      Real.exp (P.ℓ (P.cptN L Δ n v) P.η0 ω) / P.f0 ω * (Δ n a * (P.Dℓ (P.cptN L Δ n v) P.η0 ω
        (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) := by
    funext v; exact P.DrC_single L Δ n v ω a
  rw [hfun]
  exact hp

/-- **(V2), second-order clause, on the truncation band** (`hV2` of `lk_verify_truncated`, second derivatives, at
`η₀`, `e ≡ 1`): from `ass:F`(i)–(ii) near `ϑ₀` (`|D²ℓ(eₐ,e_b)| ≤ C_F m⁽²⁾ₐm⁽²⁾_b`, `m⁽²⁾_τ = 0`), eventually, for
`|u| ≤ T`, `|ω| ≤ Aₙ`: `|∂_{u_b}∂_{u_a}r| ≤ e(C_F + max(C_F,2)²)·(|Δₐ|mₐ)(|Δ_b|m_b)`. -/
theorem nlbeta_d2r_band (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hlog : ∀ a, a ≠ P.iτ → Tendsto (fun n => Δ n a * Real.log (1 + Atr n)) atTop (𝓝 0))
    (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) {ρ CF : ℝ} (hρ : 0 < ρ)
    (hFβ : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ ball P.ϑ0 ρ, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single j 1)| ≤ CF * w j ω)
    (D2ℓ : (Fin q → ℝ) → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hF2 : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω a b, |D2ℓ θ ω a (Pi.single b 1)| ≤ CF * (P.menv2 w a ω * P.menv2 w b ω))
    (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ ω : E, ‖ω‖ ≤ Atr n → ∀ a b,
      |P.D2rC D2ℓ L Δ n a u ω (Pi.single b 1)| ≤ Real.exp 1 * (CF + max CF 2 ^ 2) *
        ((|Δ n a| * P.menvC w L n a ω) * (|Δ n b| * P.menvC w L n b ω)) := by
  classical
  filter_upwards [P.nlbeta_logratio_band L Δ Atr hΔ hβL hlog T 1 one_pos, P.cptN_near L Δ hΔ hβL T ρ hρ,
    P.nlbeta_dr_band L Δ Atr hΔ hβL hlog w hw0 hρ hFβ hFj T] with n hn hnear hdr u hu ω hω a b
  have hu' : ‖u‖ ≤ T := by simpa using hu
  have hb := hnear u hu'
  set θ := P.cptN L Δ n u
  have hratio : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω = Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) := by
    rw [Real.exp_sub]; rfl
  have hr1 : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω ≤ Real.exp 1 := by
    rw [hratio]; exact Real.exp_le_exp.2 (abs_le.1 (hn u hu' ω hω)).2
  have hr0 : 0 ≤ Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω := by rw [hratio]; exact (Real.exp_pos _).le
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFβ θ hb 0)
  have hτ0 : ∀ c, D2ℓ θ ω c (Pi.single P.iτ 1) = 0 := by
    intro c
    have := hF2 θ hb ω c P.iτ
    simp only [menv2, ite_true, mul_zero] at this
    exact abs_nonpos_iff.1 this
  -- `D²ℓ(eₐ, cclm e_b) = Δ_b D²ℓ(eₐ, e_b)`
  have hcl : D2ℓ θ ω a (P.cclm (L n) (Δ n) (Pi.single b 1)) = Δ n b * D2ℓ θ ω a (Pi.single b 1) := by
    rw [P.cclm_single, map_smul, map_add, map_smul, hτ0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hval : P.D2rC D2ℓ L Δ n a u ω (Pi.single b 1) =
      Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω * (Δ n a * (Δ n b * D2ℓ θ ω a (Pi.single b 1))) +
      (Δ n a * (P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) *
        P.DrC L Δ n u P.η0 ω (Pi.single b 1) := by
    show (Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω) * (Δ n a * D2ℓ θ ω a (P.cclm (L n) (Δ n) (Pi.single b 1))) +
      (Δ n a * (P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) *
        P.DrC L Δ n u P.η0 ω (Pi.single b 1) = _
    rw [hcl]
  set Cb := max CF 2
  have hCb0 : 0 ≤ Cb := le_trans (by norm_num) (le_max_right CF 2)
  set ma := P.menvC w L n a ω
  set mb := P.menvC w L n b ω
  have hma := P.menvC_nonneg w hw0 L n a ω
  have hmb := P.menvC_nonneg w hw0 L n b ω
  have h2 : |D2ℓ θ ω a (Pi.single b 1)| ≤ CF * (ma * mb) :=
    (hF2 θ hb ω a b).trans (mul_le_mul_of_nonneg_left (mul_le_mul (P.menv2_le w L n a ω)
      (P.menv2_le w L n b ω) (P.menv2_nonneg w hw0 b ω) hma) hCF0)
  have hs := P.score_c_bound L n w hw0 hFβ hFj hb ω a
  have hd := hdr u hu ω hω b
  rw [hval]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_mul, abs_mul]
  have e1 : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω * (|Δ n a| * (|Δ n b| * |D2ℓ θ ω a (Pi.single b 1)|)) ≤
      Real.exp 1 * (|Δ n a| * (|Δ n b| * (CF * (ma * mb)))) :=
    mul_le_mul hr1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (abs_nonneg _))
      (by positivity) (Real.exp_pos _).le
  have e2 : |Δ n a| * |P.Dℓ θ P.η0 ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)| *
      |P.DrC L Δ n u P.η0 ω (Pi.single b 1)| ≤ |Δ n a| * (Cb * ma) * (Real.exp 1 * Cb * (|Δ n b| * mb)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hd (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hCb0 hma))
  have : Real.exp 1 * (|Δ n a| * (|Δ n b| * (CF * (ma * mb)))) +
      |Δ n a| * (Cb * ma) * (Real.exp 1 * Cb * (|Δ n b| * mb)) =
      Real.exp 1 * (CF + Cb ^ 2) * ((|Δ n a| * ma) * (|Δ n b| * mb)) := by ring
  linarith

/-- **(V2) on the truncation band, packaged** in the shape of `hV2` of `lk_verify_truncated` (at `η₀`, with the
centred envelopes `menvC`, `e ≡ 1`): eventually, for `|u| ≤ T`, the symbol `r = F/f₀ − 1` of the noiseless model has
`u`-derivative `DrC` and second derivative `D2rC` at every `ω`, and for `|ω| ≤ Aₙ`
`|∂ₐr| ≤ C_b|Δₐ|mₐ`, `|∂_b∂ₐr| ≤ C_b(|Δₐ|mₐ)(|Δ_b|m_b)`, with `e⁻¹ ≤ 1 + r ≤ e`. -/
theorem nlbeta_V2_band (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    (hlog : ∀ a, a ≠ P.iτ → Tendsto (fun n => Δ n a * Real.log (1 + Atr n)) atTop (𝓝 0))
    (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) {ρ CF : ℝ} (hρ : 0 < ρ)
    (hFβ : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ ball P.ϑ0 ρ, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ P.η0 ω (Pi.single j 1)| ≤ CF * w j ω)
    (D2ℓ : (Fin q → ℝ) → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hD2 : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ ω a) θ)
    (hF2 : ∀ θ ∈ ball P.ϑ0 ρ, ∀ ω a b, |D2ℓ θ ω a (Pi.single b 1)| ≤ CF * (P.menv2 w a ω * P.menv2 w b ω))
    (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, ∀ ω : E,
      HasFDerivAt (fun v => (P.p1CovC L K x Δ).rE n v P.η0 ω) (P.DrC L Δ n u P.η0 ω) u ∧
      (∀ a, HasFDerivAt (fun v => P.DrC L Δ n v P.η0 ω (Pi.single a 1)) (P.D2rC D2ℓ L Δ n a u ω) u) ∧
      (‖ω‖ ≤ Atr n →
        (Real.exp (-1) ≤ 1 + (P.p1CovC L K x Δ).rE n u P.η0 ω ∧
          1 + (P.p1CovC L K x Δ).rE n u P.η0 ω ≤ Real.exp 1) ∧
        (∀ a, |P.DrC L Δ n u P.η0 ω (Pi.single a 1)| ≤
          Real.exp 1 * max CF 2 * (|Δ n a| * P.menvC w L n a ω)) ∧
        ∀ a b, |P.D2rC D2ℓ L Δ n a u ω (Pi.single b 1)| ≤ Real.exp 1 * (CF + max CF 2 ^ 2) *
          ((|Δ n a| * P.menvC w L n a ω) * (|Δ n b| * P.menvC w L n b ω))) := by
  filter_upwards [P.cptN_near L Δ hΔ hβL T ρ hρ, P.nlbeta_range_band L K x Δ Atr hΔ hβL hlog T,
    P.nlbeta_dr_band L Δ Atr hΔ hβL hlog w hw0 hρ hFβ hFj T,
    P.nlbeta_d2r_band L Δ Atr hΔ hβL hlog w hw0 hρ hFβ hFj D2ℓ hF2 T] with n hnear hrange h1 h2 u hu ω
  have hu' : ‖u‖ ≤ T := by simpa using hu
  refine ⟨P.hasFDerivAt_r L K x Δ n u P.η0 ω,
    fun a => P.hasFDerivAt_DrC D2ℓ hD2 L K x Δ n u (hnear u hu') ω a,
    fun hω => ⟨hrange u hu ω hω, h1 u hu ω hω, h2 u hu ω hω⟩⟩
