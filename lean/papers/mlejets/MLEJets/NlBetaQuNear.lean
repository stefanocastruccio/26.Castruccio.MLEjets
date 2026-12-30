import MLEJets.NlBetaQuRange
import MLEJets.Bridge.P1TruncVerify
import MLEJets.QuordersSep
import MLEJets.NlBetaAffNearF1
import GaussianLean.Traces.GramChristoffel

/-!
# `prop:qumle`, near region: (F1) on the whole near region `𝒰ₙ` for the noiseless β-model

Paper: `supp/part1.tex` l.661-667 (proof of `prop:qumle`, *Near region*: "`𝒰ₙ` the image of
`Θ' ∩ {|β−β₀| < 2C₀/L}`"), with the truncated `thm:lk-verify` (`supp/tool_lik.tex`) and `lem:tr-sigma`(a)–(b),(d)
(`supp/tool_trace.tex`).

The near region is **not** a ball in `u`: it is the image `𝒰ₙ = {u : ϑ(n,u) ∈ Θ_c, |Δₙ_βu_β| ≤ bₙ}` of a bounded
convex raw set `Θ_c` cut at `|β − β₀| ≤ bₙ` (`bₙ = 2C₀/Lₙ` in the paper). On it:

* **`logratio_conv`** (general, any `NlBetaFamily`): for `θ` in a convex set `Θ_c ∋ ϑ₀` on which `ass:F`(i) holds
  at `η₀` (`|∂_βℓ + 2log(1+|ω|)| ≤ C_F`, `|∂_jℓ| ≤ C_Fw_j`, `0 ≤ w_j ≤ 1`), at **every** frequency,
  `|ℓ_θ − ℓ_{ϑ₀}| ≤ (1+C_F)Σₐ|θₐ − ϑ₀ₐ| + 2|β − β₀|log(1+|ω|)` (mean value theorem; `∂_τℓ = 1` exactly).
* `calU`, `convex_calU`, `cptN_beta`: the set `𝒰ₙ`, convex.
* **`range_calU`**: on `𝒰ₙ`, `e^{-B} ≤ 1 + r ≤ e^{B}` on `{|ω| ≤ Aₙ}` when `bₙlog(1+Aₙ) ≤ B_b`, and
  `1 + r ≤ e^{B₀}(1+|ω|)^{2bₙ}` everywhere (the growth `e_n` of the truncated case, `κₙ = 2bₙ`).
* **`gramDens_le_sep`** (`lem:tr-sigma`(d), general): on `c_sK^{-1/d}`-separated designs of `K` points,
  `k_Tf ≤ C_kK^{2β/d}f`.
* `setIntegral_tail_le` (general): `∫_{|ω|>A} g ≤ C_gdV_dA^{d−s}/(s−d)` for `0 ≤ g ≤ C_g|ω|^{-s}` beyond `A`.
* **`tail_calU`**: `∫_{|ω|>Aₙ}D_n ≤ C K^{2β₀/d}A^{d−s̄}` and `∫_{|ω|>Aₙ}(1+r)D_n ≤ C K^{2β₀/d}A^{d−s̄}` on `𝒰ₙ`
  (`s̄ = 2β₀ − 2b̄ > d`).
* **`nlbetaN_hF1_calU`**: (F1) for `toRepTr` of `p1CovC` on `𝒰ₙ × {η₀}` (the truncated `L²` route,
  `MLEJets.Bridge.hF1_tr`), under the rate `K^{2β₀/d}Aₙ^{d−s̄} → 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### General facts on designs and tails -/

/-- **`lem:tr-sigma`(d) for the design density**: on `c_sK^{-1/d}`-separated designs of `K ≥ 1` distinct points,
`k_Tf ≤ (c_Wc₀min(c_s,1)^{2β−d})⁻¹K^{2β/d}f` for even, positive, integrable `f ≥ c₀(1+|ω|)^{-2β}`, `2β ≥ d`. -/
theorem gramDens_le_sep (hd : 0 < d) {β : ℝ} (hβd : (d : ℝ) ≤ 2 * β) :
    ∃ cW > (0 : ℝ), ∀ (f : E → ℝ), Integrable f → (∀ ω, 0 < f ω) → (∀ ω, f (-ω) = f ω) → ∀ c0 : ℝ, 0 < c0 →
      (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → ∀ cs : ℝ, 0 < cs → ∀ (K : ℕ), 1 ≤ K →
      ∀ x : Fin K → E, Function.Injective x →
      (∀ j k, j ≠ k → cs * (K : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x j) (x k)) → ∀ ω,
        gramDens volume x f ω ≤ f ω * ((cW * c0 * min cs 1 ^ (2 * β - d))⁻¹ * (K : ℝ) ^ (2 * β / d)) := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨cW, hcW, h⟩ := MLEJets.Wendland.christDens_le_quasi (d := d) hd hβd
  refine ⟨cW, hcW, fun f hfi hpos hfe c0 hc0 hflo cs hcs K hK x hx hsep ω => ?_⟩
  set T := Finset.univ.image x with hT
  have hTc : T.card = K := by rw [hT, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hT1 : 1 ≤ T.card := by rw [hTc]; exact hK
  have hTsep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t u := by
    intro t ht u hu htu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    rw [hTc]; exact hsep j k fun h' => htu (by rw [h'])
  have hg := GaussianLean.gramDens_le_christDens hx hfi hpos hfe ω
  have hc := h f hfi c0 hc0 hflo cs hcs T hT1 hTsep ω
  rw [hTc] at hc
  have hR : 0 ≤ f ω * ((cW * c0 * min cs 1 ^ (2 * β - d))⁻¹ * (K : ℝ) ^ (2 * β / d)) := by
    have : 0 < min cs 1 := lt_min hcs one_pos
    have := (hpos ω).le
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hR).1 (hg.trans hc)

/-- **Tail integral** (general): `0 ≤ g ≤ C_g|ω|^{-s}` beyond `A > 0`, `s > d ≥ 1`, give
`∫_{|ω|>A} g ≤ C_g·d·|B₁|·A^{d−s}/(s−d)`. -/
theorem setIntegral_tail_le (hd : 1 ≤ d) {s A Cg : ℝ} (hs : (d : ℝ) < s) (hA : 0 < A) (hC : 0 ≤ Cg)
    {g : E → ℝ} (hm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hb : ∀ ω : E, A < ‖ω‖ → g ω ≤ Cg * ‖ω‖ ^ (-s)) :
    ∫ ω in (closedBall (0 : E) A)ᶜ, g ω ≤
      Cg * (d * (volume : Measure E).real (ball 0 1) * (A ^ ((d : ℝ) - s) / (s - d))) := by
  set S : Set E := (closedBall (0 : E) A)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hmem : ∀ ω : E, ω ∈ S ↔ A < ‖ω‖ := fun ω => by simp [S]
  have h := tail_int hd hs hA hC (h := S.indicator g) (hm.indicator hS).aestronglyMeasurable
    (fun ω => by by_cases hω : ω ∈ S <;> simp [hω, hg0])
    (fun ω hω => by rw [indicator_of_notMem (by rw [hmem]; exact not_lt.2 hω)])
    (fun ω hω => by rw [indicator_of_mem ((hmem ω).2 hω)]; exact hb ω hω)
  rw [← integral_indicator hS]
  exact h.2

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-! ### The log ratio on a convex set, at every frequency -/

/-- **Global log ratio** (`ass:F`(i) on a convex `Θ_c ∋ ϑ₀`, at a nuisance value `η`): for `θ ∈ Θ_c` and every
`ω`, `|ℓ_{θ,η}(ω) − ℓ_{ϑ₀,η}(ω)| ≤ (1+C_F)Σₐ|θₐ − ϑ₀ₐ| + 2|θ_β − β₀|log(1+|ω|)`. -/
theorem logratio_conv {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (h0 : P.ϑ0 ∈ Θc) (η : P2Vec r) {CF : ℝ}
    (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1)
    (hFβ : ∀ θ ∈ Θc, ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ θ ∈ Θc, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ η ω (Pi.single j 1)| ≤ CF * w j ω)
    {θ : Fin q → ℝ} (hθ : θ ∈ Θc) (ω : E) :
    |P.ℓ θ η ω - P.ℓ P.ϑ0 η ω| ≤
      (1 + CF) * ∑ a, |θ a - P.ϑ0 a| + 2 * |θ P.iβ - P.ϑ0 P.iβ| * Real.log (1 + ‖ω‖) := by
  classical
  have hCF : 0 ≤ CF := (abs_nonneg _).trans (hFβ _ h0 ω)
  set δ : Fin q → ℝ := θ - P.ϑ0
  have hlog0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  set g : ℝ → ℝ := fun t => P.ℓ (P.ϑ0 + t • δ) η ω
  set g' : ℝ → ℝ := fun t => P.Dℓ (P.ϑ0 + t • δ) η ω δ
  have hpath : ∀ t ∈ Icc (0:ℝ) 1, P.ϑ0 + t • δ ∈ Θc := by
    intro t ht
    have := hΘ.add_smul_sub_mem h0 hθ ht
    simpa [δ] using this
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => P.ϑ0 + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add P.ϑ0
    exact ((P.d1 (P.ϑ0 + t • δ) η ω).comp_hasDerivAt t hp).hasDerivWithinAt
  set G := (1 + CF) * ∑ a, |δ a| + 2 * |δ P.iβ| * Real.log (1 + ‖ω‖)
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖g' t‖ ≤ G := by
    intro t ht
    have hp := hpath t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    simp only [g']
    rw [P.Dℓ_apply_sum]
    have hper : ∀ a, |δ a * P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1)| ≤
        (1 + CF) * |δ a| + if a = P.iβ then 2 * |δ a| * Real.log (1 + ‖ω‖) else 0 := by
      intro a
      rw [abs_mul]
      by_cases haτ : a = P.iτ
      · subst haτ
        rw [P.score_τ, abs_one, mul_one, ite_eq_right P.τβ]
        nlinarith [abs_nonneg (δ P.iτ)]
      · by_cases haβ : a = P.iβ
        · subst haβ
          rw [ite_eq_left rfl]
          have h1 := hFβ _ hp ω
          have h2 : |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1)| ≤ CF + 2 * Real.log (1 + ‖ω‖) := by
            have := abs_sub (P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
              (2 * Real.log (1 + ‖ω‖))
            rw [add_sub_cancel_right, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.log (1 + ‖ω‖))] at this
            linarith
          calc |δ P.iβ| * |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1)|
              ≤ |δ P.iβ| * (CF + 2 * Real.log (1 + ‖ω‖)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ ≤ _ := by nlinarith [abs_nonneg (δ P.iβ)]
        · rw [ite_eq_right haβ, add_zero]
          have h1 := (hFj _ hp a haτ haβ ω).trans (mul_le_of_le_one_right hCF (hw1 a ω))
          calc |δ a| * |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1)| ≤ |δ a| * CF :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ ≤ _ := by nlinarith [abs_nonneg (δ a)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hper a).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ P.iβ]
    simp [G]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = P.ℓ θ η ω := by simp [g, δ]
  have hg0 : g 0 = P.ℓ P.ϑ0 η ω := by simp [g]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, mul_one] at hmv
  simpa [G, δ] using hmv

/-! ### The near region `𝒰ₙ` -/

/-- **The near region** `𝒰ₙ = {u : ϑ(n,u) ∈ Θ_c, |Δₙ_βu_β| ≤ bₙ}` (the image of `Θ_c ∩ {|β − β₀| ≤ bₙ}`). -/
def calU (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Θc : Set (Fin q → ℝ)) (b : ℕ → ℝ) (n : ℕ) : Set (Fin q → ℝ) :=
  {u | P.cptN L Δ n u ∈ Θc ∧ |Δ n P.iβ * u P.iβ| ≤ b n}

lemma cptN_beta (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) :
    P.cptN L Δ n u P.iβ = P.ϑ0 P.iβ + Δ n P.iβ * u P.iβ := by
  simp only [cptN, Pi.add_apply, P.cclm_coord, ite_eq_right P.τβ.symm, add_zero]

/-- `𝒰ₙ` is convex. -/
theorem convex_calU (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} (hΘ : Convex ℝ Θc) (b : ℕ → ℝ)
    (n : ℕ) : Convex ℝ (P.calU L Δ Θc b n) := by
  have h1 : Convex ℝ ((P.cclm (L n) (Δ n) : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ)) ⁻¹' ((fun v => P.ϑ0 + v) ⁻¹' Θc)) :=
    (hΘ.translate_preimage_right P.ϑ0).linear_preimage _
  have h2 : Convex ℝ ((Δ n P.iβ • (LinearMap.proj P.iβ : (Fin q → ℝ) →ₗ[ℝ] ℝ)) ⁻¹' Icc (-b n) (b n)) :=
    (convex_Icc _ _).linear_preimage _
  convert h1.inter h2 using 1
  ext u
  simp only [calU, mem_ofPred_eq, mem_inter_iff, mem_preimage, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, mem_Icc, ContinuousLinearMap.coe_coe, abs_le]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by simpa [cptN, add_comm] using h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨by simpa [cptN, add_comm] using h, h'⟩


/-! ### Hypotheses on the near region -/

/-- **`ass:F`(i) on `Θ_c × H` and the nuisance bracket** (the hypotheses of the near region of `prop:qumle` used
here): `Θ_c` convex, containing `ϑ₀`, bounded (`Σₐ|θₐ − ϑ₀ₐ| ≤ R`); on `Θ_c × H`,
`|∂_βℓ + 2log(1+|ω|)| ≤ C_F`, `|∂_jℓ| ≤ C_Fw_j` (`0 ≤ w_j ≤ 1`) for the coordinates other than `τ`, `β`; and
`|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ B_H` on `H ∋ η₀` (e.g. from `|∂_ηlog f| ≤ C` on a bounded `H`). -/
structure QuNearF (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (w : Fin q → E → ℝ) (R CF BH : ℝ) : Prop where
  conv : Convex ℝ Θc
  mem0 : P.ϑ0 ∈ Θc
  bdd : ∀ θ ∈ Θc, ∑ a, |θ a - P.ϑ0 a| ≤ R
  w0 : ∀ j ω, 0 ≤ w j ω
  w1 : ∀ j ω, w j ω ≤ 1
  Fβ : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF
  Fj : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ η ω (Pi.single j 1)| ≤ CF * w j ω
  nuis : ∀ η ∈ H, ∀ ω, |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω| ≤ BH
  η0mem : P.η0 ∈ H

lemma QuNearF.CF_nonneg {P : NlBetaFamily q r d} {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {R CF BH : ℝ} (h : P.QuNearF Θc H w R CF BH) : 0 ≤ CF :=
  (abs_nonneg _).trans (h.Fβ _ h.mem0 _ h.η0mem 0)

lemma QuNearF.BH_nonneg {P : NlBetaFamily q r d} {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {R CF BH : ℝ} (h : P.QuNearF Θc H w R CF BH) : 0 ≤ BH :=
  (abs_nonneg _).trans (h.nuis _ h.η0mem 0)

lemma QuNearF.R_nonneg {P : NlBetaFamily q r d} {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {R CF BH : ℝ} (h : P.QuNearF Θc H w R CF BH) : 0 ≤ R :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h.bdd _ h.mem0)

/-! ### Range and growth of the spectral ratio on `𝒰ₙ × H` -/

lemma one_add_rE (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (η : P2Vec r) (ω : E) :
    1 + (P.p1CovC L K x Δ).rE n u η ω = Real.exp (P.ℓ (P.cptN L Δ n u) η ω - P.ℓ P.ϑ0 P.η0 ω) := by
  simp only [P1CovData.rE, p1CovC, f0, Real.exp_sub]
  ring

/-- **Range and growth on `𝒰ₙ × H`**: for `u ∈ 𝒰ₙ`, `η ∈ H`, with `B₀ = (1+C_F)R + B_H`:
`|log(1 + r)| ≤ B₀ + 2bₙlog(1+|ω|)` at every `ω`; hence `1 + r ≤ e^{B₀}(1+|ω|)^{2bₙ}` everywhere and
`e^{-(B₀+2B_b)} ≤ 1 + r ≤ e^{B₀+2B_b}` on `{|ω| ≤ A}` when `bₙlog(1+A) ≤ B_b`. -/
theorem range_calU (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ P.calU L Δ Θc b n)
    {η : P2Vec r} (hη : η ∈ H) :
    (∀ ω : E, |P.ℓ (P.cptN L Δ n u) η ω - P.ℓ P.ϑ0 P.η0 ω| ≤
      ((1 + CF) * R + BH) + 2 * b n * Real.log (1 + ‖ω‖)) ∧
    (∀ ω : E, 1 + (P.p1CovC L K x Δ).rE n u η ω ≤ Real.exp ((1 + CF) * R + BH) * (1 + ‖ω‖) ^ (2 * b n)) ∧
    ∀ (A Bb : ℝ), b n * Real.log (1 + A) ≤ Bb → ∀ ω : E, ‖ω‖ ≤ A →
      Real.exp (-(((1 + CF) * R + BH) + 2 * Bb)) ≤ 1 + (P.p1CovC L K x Δ).rE n u η ω ∧
        1 + (P.p1CovC L K x Δ).rE n u η ω ≤ Real.exp (((1 + CF) * R + BH) + 2 * Bb) := by
  obtain ⟨hθ, hb⟩ := hu
  have hCF := hN.CF_nonneg
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hb
  have hβ : |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| ≤ b n := by rw [P.cptN_beta]; simpa using hb
  have hmain : ∀ ω : E, |P.ℓ (P.cptN L Δ n u) η ω - P.ℓ P.ϑ0 P.η0 ω| ≤
      ((1 + CF) * R + BH) + 2 * b n * Real.log (1 + ‖ω‖) := fun ω => by
    have h := P.logratio_conv hN.conv hN.mem0 η w hN.w0 hN.w1 (fun θ hθ => hN.Fβ θ hθ η hη)
      (fun θ hθ => hN.Fj θ hθ η hη) hθ ω
    have hn := hN.nuis η hη ω
    have hlog0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
    have h1 := mul_le_mul_of_nonneg_left (hN.bdd _ hθ) (by linarith : (0:ℝ) ≤ 1 + CF)
    have h2 := mul_le_mul_of_nonneg_right hβ hlog0
    have h3 := abs_sub_le (P.ℓ (P.cptN L Δ n u) η ω) (P.ℓ P.ϑ0 η ω) (P.ℓ P.ϑ0 P.η0 ω)
    nlinarith
  refine ⟨hmain, fun ω => ?_, fun A Bb hAB ω hω => ?_⟩
  · rw [P.one_add_rE]
    have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ((hmain ω).trans (le_of_eq ?_)))
    ring
  · rw [P.one_add_rE]
    have hlogA : b n * Real.log (1 + ‖ω‖) ≤ Bb :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [norm_nonneg ω]) (by linarith)) hb0).trans hAB
    have h := hmain ω
    rw [abs_le] at h
    constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith

/-! ### Tails of the design measure on `𝒰ₙ × H` -/

/-- **Tails on `𝒰ₙ × H`** (`lem:tr-sigma`(b) with (d)): on `c_sK^{-1/d}`-separated designs, for `u ∈ 𝒰ₙ`, `η ∈ H`,
`bₙ ≤ b̄`, `s̄ = 2β₀ − 2b̄ > d` and `A ≥ 1`, both `∫_{|ω|>A}D_n` and `∫_{|ω|>A}(1+r_{u,η})D_n` are at most
`C·K^{2β₀/d}A^{d−s̄}` with `C` independent of `n`, `u`, `η`, `A`. -/
theorem tail_calU (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH)
    {cs : ℝ} (hcs : 0 < cs) {bbar : ℝ} (hbbar : 0 ≤ bbar) (hs : (d : ℝ) < 2 * P.β0 - 2 * bbar) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (Wh : (P.p1CovC L Kd x Δ).Whitening) (b : ℕ → ℝ) (n : ℕ), 1 ≤ Kd n →
      Function.Injective (x n) →
      (∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) → b n ≤ bbar →
      ∀ A : ℝ, 1 ≤ A →
      (∫ ω in (closedBall (0 : E) A)ᶜ, (P.p1CovC L Kd x Δ).gD n ω ≤
          Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * A ^ ((d : ℝ) - (2 * P.β0 - 2 * bbar)))) ∧
      ∀ u ∈ P.calU L Δ Θc b n, ∀ η ∈ H,
        ∫ ω in (closedBall (0 : E) A)ᶜ, (1 + (P.p1CovC L Kd x Δ).rE n u η ω) * (P.p1CovC L Kd x Δ).gD n ω ≤
          Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * A ^ ((d : ℝ) - (2 * P.β0 - 2 * bbar))) := by
  have hd1 : 1 ≤ d := hd
  have hβd : (d : ℝ) ≤ 2 * P.β0 := P.dim_lt.le
  obtain ⟨cW, hcW, hk⟩ := gramDens_le_sep (d := d) hd hβd
  set s := 2 * P.β0 - 2 * bbar with hsdef
  set Ck := (cW * P.c0 * min cs 1 ^ (2 * P.β0 - d))⁻¹ with hCk
  have hCk0 : 0 ≤ Ck := by have : 0 < min cs 1 := lt_min hcs one_pos; have := P.c0_pos; positivity
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set B0 := Real.exp ((1 + CF) * R + BH)
  set Ct := (max B0 1) * Ck * P.C0 * (d * V * (1 / (s - d)))
  have hsd : 0 < s - d := by linarith
  have hC0 : 0 < P.C0 := P.C0_pos
  refine ⟨Ct, by positivity, fun Wh b n hK hx hsep hbn A hA => ?_⟩
  have hA0 : 0 < A := by linarith
  set Kp := (Kd n : ℝ) ^ (2 * P.β0 / d)
  have hKp : 0 ≤ Kp := by positivity
  have hf0pos : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hgD : ∀ ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp) := fun ω =>
    hk P.f0 (P.integrable_exp _ _) hf0pos (fun ω => by simp only [f0, P.even]) P.c0 P.c0_pos P.lo cs hcs
      (Kd n) hK (x n) hx hsep ω
  have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  have hpow : ∀ (e : ℝ), e ≤ -s → ∀ ω : E, A < ‖ω‖ → (1 + ‖ω‖) ^ e ≤ ‖ω‖ ^ (-s) := by
    intro e he ω hω
    have h1 : 1 ≤ ‖ω‖ := hA.trans hω.le
    have he0 : e ≤ 0 := he.trans (by linarith)
    calc (1 + ‖ω‖) ^ e ≤ ‖ω‖ ^ e := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he0
      _ ≤ ‖ω‖ ^ (-s) := Real.rpow_le_rpow_of_exponent_le h1 he
  have hconst : ∀ c : ℝ, 0 ≤ c → c ≤ max B0 1 →
      c * Ck * Kp * P.C0 * (d * V * (A ^ ((d : ℝ) - s) / (s - d))) ≤ Ct * (Kp * A ^ ((d : ℝ) - s)) := by
    intro c hc0 hc
    have hAp : 0 ≤ A ^ ((d : ℝ) - s) := by positivity
    have : c * Ck * Kp * P.C0 * (d * V * (A ^ ((d : ℝ) - s) / (s - d))) =
        c * (Ck * P.C0 * (d * V * (1 / (s - d))) * (Kp * A ^ ((d : ℝ) - s))) := by
      field_simp
    rw [this]
    have h2 : 0 ≤ Ck * P.C0 * (d * V * (1 / (s - d))) * (Kp * A ^ ((d : ℝ) - s)) := by positivity
    calc c * (Ck * P.C0 * (d * V * (1 / (s - d))) * (Kp * A ^ ((d : ℝ) - s)))
        ≤ max B0 1 * (Ck * P.C0 * (d * V * (1 / (s - d))) * (Kp * A ^ ((d : ℝ) - s))) :=
          mul_le_mul_of_nonneg_right hc h2
      _ = _ := by simp only [Ct]; ring
  constructor
  · have h := setIntegral_tail_le hd1 (s := s) (by linarith) hA0
      (Cg := Ck * Kp * P.C0) (by positivity) (g := (P.p1CovC L Kd x Δ).gD n)
      (P1CovData.measurable_gD _ n) hgD0 (fun ω hω => by
        calc (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp) := hgD ω
          _ ≤ (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * (Ck * Kp) :=
              mul_le_mul_of_nonneg_right (P.hi ω) (by positivity)
          _ ≤ (P.C0 * ‖ω‖ ^ (-s)) * (Ck * Kp) := by
              gcongr; exact hpow _ (by linarith) ω hω
          _ = Ck * Kp * P.C0 * ‖ω‖ ^ (-s) := by ring)
    refine h.trans ?_
    have := hconst 1 zero_le_one (le_max_right _ _)
    simpa [mul_assoc] using this
  · intro u hu η hη
    obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hu hη
    have h := setIntegral_tail_le hd1 (s := s) (by linarith) hA0
      (Cg := B0 * Ck * Kp * P.C0) (by positivity)
      (g := fun ω => (1 + (P.p1CovC L Kd x Δ).rE n u η ω) * (P.p1CovC L Kd x Δ).gD n ω)
      ((measurable_const.add (P1CovData.measurable_rE _ n u η)).mul (P1CovData.measurable_gD _ n))
      (fun ω => mul_nonneg (by rw [P.one_add_rE]; exact (Real.exp_pos _).le) (hgD0 ω)) (fun ω hω => by
        have h1 := hgrow ω
        have hp : (1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ ‖ω‖ ^ (-s) := by
          rw [← Real.rpow_add (by linarith [norm_nonneg ω])]
          exact hpow _ (by linarith) ω hω
        calc (1 + (P.p1CovC L Kd x Δ).rE n u η ω) * (P.p1CovC L Kd x Δ).gD n ω
            ≤ (B0 * (1 + ‖ω‖) ^ (2 * b n)) * (P.f0 ω * (Ck * Kp)) :=
              mul_le_mul h1 (hgD ω) (hgD0 ω) (by positivity)
          _ ≤ (B0 * (1 + ‖ω‖) ^ (2 * b n)) * ((P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * (Ck * Kp)) := by
              gcongr; exact P.hi ω
          _ = B0 * Ck * Kp * P.C0 * ((1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ (-(2 * P.β0))) := by ring
          _ ≤ B0 * Ck * Kp * P.C0 * ‖ω‖ ^ (-s) := by gcongr)
    refine h.trans ?_
    have hB0 : 0 ≤ B0 := (Real.exp_pos _).le
    have := hconst B0 hB0 (le_max_left _ _)
    simpa [mul_assoc] using this

/-- **(F1) on the near region `𝒰ₙ × H`** for the noiseless β-model (truncated `L²` route, `hF1_tr`): on
`c_sK^{-1/d}`-separated designs, under `QuNearF`, the cut `0 ≤ bₙ ≤ b̄`, `2β₀ − 2b̄ > d`, a truncation band
`Aₙ ≥ 1` with `bₙlog(1+Aₙ) ≤ B_b` and the rate `K^{2β₀/d}Aₙ^{d−(2β₀−2b̄)} → 0`, the spectrum of `I + Eₙ(u,η)` lies
in a fixed `[c, C]`, `c > 0`, for all `u ∈ 𝒰ₙ`, `η ∈ H`. -/
theorem nlbetaN_hF1_calU (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH)
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar : ℝ} (hbbar : 0 ≤ bbar) (hs : (d : ℝ) < 2 * P.β0 - 2 * bbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - 2 * bbar)))
      atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    HF1 ((P.p1CovC L Kd x Δ).toRepTr Wh DrE D2rE Me (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H := by
  obtain ⟨Ct, hCt, htail⟩ := P.tail_calU hd L Kd x Δ hN hcs hbbar hs
  have hr := hrate.const_mul Ct
  rw [mul_zero] at hr
  have hev1 := hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  have hev2 := hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  set B := ((1 + CF) * R + BH) + 2 * Bb
  have hBb : 0 ≤ Bb := by
    obtain ⟨n, hn1, hn2⟩ := (hbA.and hA1).exists
    have : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    exact (mul_nonneg (hb0 n) this).trans hn1
  have hB : 0 ≤ B := by
    have := hN.CF_nonneg; have := hN.R_nonneg; have := hN.BH_nonneg
    positivity
  refine hF1_tr Wh DrE D2rE Me _ _ kl₁ kl₂ (c := Real.exp (-B)) (C' := Real.exp B) (ε := 1 / 2) (ε' := 1)
    (Atr := Atr) (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) (by norm_num) ?_ ?_ ?_ ?_
  · filter_upwards [hbA] with n hn u hu η hη ω hω
    exact (P.range_calU L Kd x Δ hN b hu hη).2.2 (Atr n) Bb hn ω hω
  · filter_upwards with n u hu η hη ω hω
    rw [P.one_add_rE]; exact (Real.exp_pos _).le
  · filter_upwards [hbn, hA1, hev1] with n hbn' hA hev
    exact ((htail Wh b n (hK n) (hx n) (hsep n) hbn' (Atr n) hA).1).trans hev
  · filter_upwards [hbn, hA1, hev2] with n hbn' hA hev u hu η hη
    exact ((htail Wh b n (hK n) (hx n) (hsep n) hbn' (Atr n) hA).2 u hu η hη).trans hev

/-! ### (E) on the near region `𝒰ₙ × H` -/

/-- The centred score bound `|Dℓ_{θ,η}(eₐ) + [a=β]2Lₙ| ≤ max(C_F,2)·mₐ` (`ass:F`(i)) at any `(θ,η)` where
`ass:F`(i) holds. -/
theorem score_c_bound_at (L : ℕ → ℝ) (n : ℕ) (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) {CF : ℝ}
    {θ : Fin q → ℝ} {η : P2Vec r}
    (hFβ : ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ CF)
    (hFj : ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω, |P.Dℓ θ η ω (Pi.single j 1)| ≤ CF * w j ω) (ω : E) (a : Fin q) :
    |P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)| ≤ max CF 2 * P.menvC w L n a ω := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFβ 0)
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
      have h1 := hFβ ω
      have h2 : |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * L n| ≤
          |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| +
            2 * |Real.log (1 + ‖ω‖) - L n| := by
        have := abs_add_le (P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
          (-2 * (Real.log (1 + ‖ω‖) - L n))
        rw [abs_mul, show |(-2:ℝ)| = 2 by norm_num] at this
        convert this using 2; ring
      nlinarith [abs_nonneg (Real.log (1 + ‖ω‖) - L n)]
    · simp only [haτ, haβ, ite_false, add_zero]
      exact (hFj a haτ haβ ω).trans (mul_le_mul_of_nonneg_right hmax (hw0 a ω))

/-- `∂_{u_a}r_{u,η} = (f_{ϑ,η}/f₀)·Δₐ(Dℓ_{ϑ,η}(eₐ) + [a = β]2Lₙ)` at every `(u,η)`. -/
lemma DrC_single_eta (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (η : P2Vec r) (ω : E) (a : Fin q) :
    P.DrC L Δ n u η ω (Pi.single a 1) = Real.exp (P.ℓ (P.cptN L Δ n u) η ω) / P.f0 ω *
      (Δ n a * (P.Dℓ (P.cptN L Δ n u) η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) := by
  show (Real.exp (P.ℓ (P.cptN L Δ n u) η ω) / P.f0 ω) *
    P.Dℓ (P.cptN L Δ n u) η ω (P.cclm (L n) (Δ n) (Pi.single a 1)) = _
  rw [P.cclm_single, map_smul, map_add, map_smul, P.score_τ, smul_eq_mul, smul_eq_mul, mul_one]

/-- **The second `u`-derivative of `r_{u,η}`** at a nuisance value `η`:
`∂_{u_b}∂_{u_a}r = (f_{ϑ,η}/f₀)Δₐ D²ℓ_{ϑ,η}(eₐ, cclm e_b) + Δₐ(Dℓ_{ϑ,η}(eₐ) + [a=β]2Lₙ)·∂_{u_b}r`. -/
def D2rN (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ)
    (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : P2Vec r) (ω : E) : (Fin q → ℝ) →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (P.cptN L Δ n u) η ω) / P.f0 ω) •
      (Δ n a • (D2ℓ (P.cptN L Δ n u) η ω a).comp (P.cclm (L n) (Δ n))) +
    (Δ n a * (P.Dℓ (P.cptN L Δ n u) η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) •
      P.DrC L Δ n u η ω

/-- **`D2rN` is the derivative of `u ↦ ∂_{u_a}r_{u,η}`** wherever `D²ℓ` is the derivative of the score at
`(ϑ(n,u), η)`. -/
theorem hasFDerivAt_DrN (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ)
    (η : P2Vec r)
    (hD2 : ∀ ω a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ (P.cptN L Δ n u) η ω a)
      (P.cptN L Δ n u)) (ω : E) (a : Fin q) :
    HasFDerivAt (fun v => P.DrC L Δ n v η ω (Pi.single a 1)) (P.D2rN D2ℓ L Δ n a u η ω) u := by
  have hc : HasFDerivAt (fun u' => P.cptN L Δ n u') (P.cclm (L n) (Δ n)) u := by
    have := (P.cclm (L n) (Δ n)).hasFDerivAt (x := u)
    simpa [cptN] using this.const_add P.ϑ0
  have hr := (P.hasFDerivAt_r L K x Δ n u η ω).add_const 1
  have hr' : HasFDerivAt (fun v => Real.exp (P.ℓ (P.cptN L Δ n v) η ω) / P.f0 ω)
      (P.DrC L Δ n u η ω) u := by
    convert hr using 1; funext v; simp [p1CovC]
  have hs : HasFDerivAt (fun v => Δ n a * (P.Dℓ (P.cptN L Δ n v) η ω (Pi.single a 1) +
      (if a = P.iβ then 2 * L n else 0))) (Δ n a • (D2ℓ (P.cptN L Δ n u) η ω a).comp (P.cclm (L n) (Δ n))) u :=
    (((hD2 ω a).comp u hc).add_const _).const_mul _
  have hp := hr'.mul hs
  have hfun : (fun v => P.DrC L Δ n v η ω (Pi.single a 1)) = fun v =>
      Real.exp (P.ℓ (P.cptN L Δ n v) η ω) / P.f0 ω * (Δ n a * (P.Dℓ (P.cptN L Δ n v) η ω
        (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) := by
    funext v; exact P.DrC_single_eta L Δ n v η ω a
  rw [hfun]
  exact hp

/-- Second-order hypotheses `ass:F`(ii) on `Θ_c × H`: `D²ℓ` is the derivative of the score, with
`|D²ℓ(eₐ,e_b)| ≤ C_F m⁽²⁾ₐm⁽²⁾_b` (`m⁽²⁾_τ = 0`, the `C²` form of `∂_τℓ ≡ 1`). -/
structure QuNearF2 (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (w : Fin q → E → ℝ) (CF : ℝ)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) : Prop where
  D2 : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ
  F2 : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω a b, |D2ℓ θ η ω a (Pi.single b 1)| ≤ CF * (P.menv2 w a ω * P.menv2 w b ω)

/-- **First-order symbol bound on `𝒰ₙ × H`, every frequency**:
`|∂ₐr_{u,η}| ≤ e^{B₀}max(C_F,2)·(|Δₐ|mₐ)·(1+|ω|)^{2bₙ}`, `B₀ = (1+C_F)R + B_H`. -/
theorem dr_calU (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH)
    (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ P.calU L Δ Θc b n) {η : P2Vec r} (hη : η ∈ H) (ω : E)
    (a : Fin q) :
    |P.DrC L Δ n u η ω (Pi.single a 1)| ≤
      Real.exp ((1 + CF) * R + BH) * max CF 2 * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n) := by
  obtain ⟨-, hgrow, -⟩ := P.range_calU L K x Δ hN b hu hη
  have hθ := hu.1
  set θ := P.cptN L Δ n u
  set g := Real.exp ((1 + CF) * R + BH) * (1 + ‖ω‖) ^ (2 * b n)
  have hratio : Real.exp (P.ℓ θ η ω) / P.f0 ω = 1 + (P.p1CovC L K x Δ).rE n u η ω := by
    rw [P.one_add_rE, Real.exp_sub]; rfl
  have hr1 : Real.exp (P.ℓ θ η ω) / P.f0 ω ≤ g := by rw [hratio]; exact hgrow ω
  have hr0 : 0 ≤ Real.exp (P.ℓ θ η ω) / P.f0 ω := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hsc := P.score_c_bound_at L n w hN.w0 (hN.Fβ θ hθ η hη) (hN.Fj θ hθ η hη) ω a
  rw [P.DrC_single_eta, abs_mul, abs_of_nonneg hr0, abs_mul]
  calc Real.exp (P.ℓ θ η ω) / P.f0 ω * (|Δ n a| *
        |P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)|)
      ≤ g * (|Δ n a| * (max CF 2 * P.menvC w L n a ω)) :=
        mul_le_mul hr1 (mul_le_mul_of_nonneg_left hsc (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = _ := by simp only [g]; ring

/-- **(V2) on `𝒰ₙ × H`, at every frequency** (truncated case, `e_n = (1+|ω|)^{2bₙ}`): for `u ∈ 𝒰ₙ`, `η ∈ H`,
`|∂ₐr| ≤ e^{B₀}max(C_F,2)·(|Δₐ|mₐ)·e_n` and `|∂_b∂ₐr| ≤ e^{B₀}(C_F + max(C_F,2)²)(|Δₐ|mₐ)(|Δ_b|m_b)·e_n`,
`B₀ = (1+C_F)R + B_H`. -/
theorem V2_calU (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H w CF D2ℓ)
    (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ P.calU L Δ Θc b n) {η : P2Vec r} (hη : η ∈ H) (ω : E) :
    (∀ a, |P.DrC L Δ n u η ω (Pi.single a 1)| ≤
      Real.exp ((1 + CF) * R + BH) * max CF 2 * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n)) ∧
    ∀ a b', |P.D2rN D2ℓ L Δ n a u η ω (Pi.single b' 1)| ≤ Real.exp ((1 + CF) * R + BH) * (CF + max CF 2 ^ 2) *
      ((|Δ n a| * P.menvC w L n a ω) * (|Δ n b'| * P.menvC w L n b' ω)) * (1 + ‖ω‖) ^ (2 * b n) := by
  classical
  obtain ⟨-, hgrow, -⟩ := P.range_calU L K x Δ hN b hu hη
  have hθ := hu.1
  have hw0 := hN.w0
  set θ := P.cptN L Δ n u
  set g := Real.exp ((1 + CF) * R + BH) * (1 + ‖ω‖) ^ (2 * b n)
  have hratio : Real.exp (P.ℓ θ η ω) / P.f0 ω = 1 + (P.p1CovC L K x Δ).rE n u η ω := by
    rw [P.one_add_rE, Real.exp_sub]; rfl
  have hr1 : Real.exp (P.ℓ θ η ω) / P.f0 ω ≤ g := by rw [hratio]; exact hgrow ω
  have hr0 : 0 ≤ Real.exp (P.ℓ θ η ω) / P.f0 ω := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hCF0 : 0 ≤ CF := hN.CF_nonneg
  set Cb := max CF 2
  have hCb0 : 0 ≤ Cb := le_trans (by norm_num) (le_max_right CF 2)
  have hsc := P.score_c_bound_at L n w hw0 (hN.Fβ θ hθ η hη) (hN.Fj θ hθ η hη) ω
  have hdr : ∀ a, |P.DrC L Δ n u η ω (Pi.single a 1)| ≤ g * Cb * (|Δ n a| * P.menvC w L n a ω) := by
    intro a
    rw [P.DrC_single_eta, abs_mul, abs_of_nonneg hr0, abs_mul]
    calc Real.exp (P.ℓ θ η ω) / P.f0 ω * (|Δ n a| *
          |P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)|)
        ≤ g * (|Δ n a| * (Cb * P.menvC w L n a ω)) :=
          mul_le_mul hr1 (mul_le_mul_of_nonneg_left (hsc a) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  refine ⟨fun a => (hdr a).trans (le_of_eq (by simp only [g]; ring)), fun a b' => ?_⟩
  have hτ0 : ∀ c, D2ℓ θ η ω c (Pi.single P.iτ 1) = 0 := by
    intro c
    have := hN2.F2 θ hθ η hη ω c P.iτ
    simp only [menv2, ite_true, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have hcl : D2ℓ θ η ω a (P.cclm (L n) (Δ n) (Pi.single b' 1)) = Δ n b' * D2ℓ θ η ω a (Pi.single b' 1) := by
    rw [P.cclm_single, map_smul, map_add, map_smul, hτ0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hval : P.D2rN D2ℓ L Δ n a u η ω (Pi.single b' 1) =
      Real.exp (P.ℓ θ η ω) / P.f0 ω * (Δ n a * (Δ n b' * D2ℓ θ η ω a (Pi.single b' 1))) +
      (Δ n a * (P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) *
        P.DrC L Δ n u η ω (Pi.single b' 1) := by
    show (Real.exp (P.ℓ θ η ω) / P.f0 ω) * (Δ n a * D2ℓ θ η ω a (P.cclm (L n) (Δ n) (Pi.single b' 1))) +
      (Δ n a * (P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))) *
        P.DrC L Δ n u η ω (Pi.single b' 1) = _
    rw [hcl]
  set ma := P.menvC w L n a ω
  set mb := P.menvC w L n b' ω
  have hma := P.menvC_nonneg w hw0 L n a ω
  have hmb := P.menvC_nonneg w hw0 L n b' ω
  have h2 : |D2ℓ θ η ω a (Pi.single b' 1)| ≤ CF * (ma * mb) :=
    (hN2.F2 θ hθ η hη ω a b').trans (mul_le_mul_of_nonneg_left (mul_le_mul (P.menv2_le w L n a ω)
      (P.menv2_le w L n b' ω) (P.menv2_nonneg w hw0 b' ω) hma) hCF0)
  have hg0 : 0 ≤ g := by positivity
  rw [hval]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_mul, abs_mul]
  have e1 : Real.exp (P.ℓ θ η ω) / P.f0 ω * (|Δ n a| * (|Δ n b'| * |D2ℓ θ η ω a (Pi.single b' 1)|)) ≤
      g * (|Δ n a| * (|Δ n b'| * (CF * (ma * mb)))) :=
    mul_le_mul hr1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (abs_nonneg _))
      (by positivity) hg0
  have e2 : |Δ n a| * |P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0)| *
      |P.DrC L Δ n u η ω (Pi.single b' 1)| ≤ |Δ n a| * (Cb * ma) * (g * Cb * (|Δ n b'| * mb)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hsc a) (abs_nonneg _)) (hdr b') (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hCb0 hma))
  have : g * (|Δ n a| * (|Δ n b'| * (CF * (ma * mb)))) + |Δ n a| * (Cb * ma) * (g * Cb * (|Δ n b'| * mb)) =
      Real.exp ((1 + CF) * R + BH) * (CF + Cb ^ 2) * ((|Δ n a| * ma) * (|Δ n b'| * mb)) *
        (1 + ‖ω‖) ^ (2 * b n) := by
    simp only [g]; ring
  linarith

/-- The envelope of the truncated case on `𝒰ₙ`: `M_a = C_*·(|Δₙₐ|mₐ)·(1+|ω|)^{2bₙ}`. -/
def MeC (w : Fin q → E → ℝ) (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (b : ℕ → ℝ) (Cs : ℝ) (n : ℕ) (a : Fin q)
    (ω : E) : ℝ :=
  Cs * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n)

/-- The constant `C_* = max(e^{B₀}(C_F + max(C_F,2)²), 1)` of the envelope. -/
def CsN (R CF BH : ℝ) : ℝ := max (Real.exp ((1 + CF) * R + BH) * (CF + max CF 2 ^ 2)) 1

/-- **(E) on `𝒰ₙ × H`** for `toRepTr` of `p1CovC` with the envelope `MeC` (`C_* = CsN`), from `ass:F`(i)–(ii) on
`Θ_c × H` and the nuisance bracket (`QuNearF`, `QuNearF2`). -/
theorem nlbetaN_hE_calU (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H w CF D2ℓ)
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (Wh : (P.p1CovC L Kd x Δ).Whitening) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    HE ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
        (P.MeC w L Δ b (CsN R CF BH)) (P.calU L Δ Θc b) H kl₁ kl₂) (P.calU L Δ Θc b) H := by
  have hCF0 : 0 ≤ CF := hN.CF_nonneg
  set Cb' := Real.exp ((1 + CF) * R + BH) * (CF + max CF 2 ^ 2)
  have hCb' : 0 ≤ Cb' := by positivity
  refine hE_tr_prod Wh _ _ _ _ _ kl₁ kl₂ (Δm := fun n a ω => |Δ n a| * P.menvC w L n a ω)
    (e := fun n a ω => (1 + ‖ω‖) ^ (2 * b n)) hCb' le_rfl (fun n a ω => rfl)
    (fun n a ω => mul_nonneg (abs_nonneg _) (P.menvC_nonneg w hN.w0 L n a ω))
    (fun n a ω => Real.one_le_rpow (by linarith [norm_nonneg ω]) (by linarith [hb0 n])) ?_
  filter_upwards with n u hu η hη ω
  obtain ⟨h1, h2⟩ := P.V2_calU L Kd x Δ hN hN2 b hu hη ω
  have hCb : max CF 2 ≤ CF + max CF 2 ^ 2 := by
    have : 2 ≤ max CF 2 := le_max_right _ _
    nlinarith
  refine ⟨P.hasFDerivAt_r L Kd x Δ n u η ω,
    fun a => P.hasFDerivAt_DrN D2ℓ L Kd x Δ n u η (hN2.D2 _ hu.1 η hη) ω a, fun a => (h1 a).trans ?_,
    fun a b' => (h2 a b').trans (le_of_eq (by rw [min_self]))⟩
  have hm := mul_nonneg (abs_nonneg (Δ n a)) (P.menvC_nonneg w hN.w0 L n a ω)
  have he : 0 ≤ (1 + ‖ω‖) ^ (2 * b n) := by positivity
  have hx : 0 ≤ Real.exp ((1 + CF) * R + BH) := (Real.exp_pos _).le
  calc Real.exp ((1 + CF) * R + BH) * max CF 2 * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n)
      ≤ Cb' * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n) := by
        gcongr
        exact mul_le_mul_of_nonneg_left hCb hx
    _ = _ := rfl

/-! ### General tail bound against the design density, and (F2) -/

/-- **Tail of a polynomially growing symbol against `μ_T`** (`lem:tr-sigma`(b),(d)): on `c_sK^{-1/d}`-separated
designs, for `0 ≤ g ≤ C_g(1+|ω|)^p` beyond `A ≥ 1` with `p ≤ p̄`, `2β₀ − p̄ > d`: `g D_n` is integrable on
`{|ω| > A}` and `∫_{|ω|>A} gD_n ≤ C_g·C_t·K^{2β₀/d}A^{d−(2β₀−p̄)}`, `C_t` independent of `n`, `g`, `A`. -/
theorem tail_gD_le (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {cs : ℝ} (hcs : 0 < cs) {pbar : ℝ} (hpbar : 0 ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (Wh : (P.p1CovC L Kd x Δ).Whitening) (n : ℕ), 1 ≤ Kd n →
      Function.Injective (x n) →
      (∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) →
      ∀ A : ℝ, 1 ≤ A → ∀ (g : E → ℝ) (Cg p : ℝ), 0 ≤ Cg → p ≤ pbar → Measurable g → (∀ ω, 0 ≤ g ω) →
      (∀ ω : E, A < ‖ω‖ → g ω ≤ Cg * (1 + ‖ω‖) ^ p) →
      IntegrableOn (fun ω => g ω * (P.p1CovC L Kd x Δ).gD n ω) (closedBall (0 : E) A)ᶜ ∧
      ∫ ω in (closedBall (0 : E) A)ᶜ, g ω * (P.p1CovC L Kd x Δ).gD n ω ≤
        Cg * (Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * A ^ ((d : ℝ) - (2 * P.β0 - pbar)))) := by
  have hd1 : 1 ≤ d := hd
  have hβd : (d : ℝ) ≤ 2 * P.β0 := P.dim_lt.le
  obtain ⟨cW, hcW, hk⟩ := gramDens_le_sep (d := d) hd hβd
  set s := 2 * P.β0 - pbar with hsdef
  set Ck := (cW * P.c0 * min cs 1 ^ (2 * P.β0 - d))⁻¹ with hCk
  have hCk0 : 0 ≤ Ck := by have : 0 < min cs 1 := lt_min hcs one_pos; have := P.c0_pos; positivity
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsd : 0 < s - d := by linarith
  have hC0 : 0 < P.C0 := P.C0_pos
  set Ct := Ck * P.C0 * (d * V * (1 / (s - d)))
  refine ⟨Ct, by positivity, fun Wh n hK hx hsep A hA g Cg p hCg hp hgm hg0 hgb => ?_⟩
  have hA0 : 0 < A := by linarith
  set Kp := (Kd n : ℝ) ^ (2 * P.β0 / d)
  have hKp : 0 ≤ Kp := by positivity
  have hgD : ∀ ω, (P.p1CovC L Kd x Δ).gD n ω ≤ P.f0 ω * (Ck * Kp) := fun ω =>
    hk P.f0 (P.integrable_exp _ _) (fun ω => Real.exp_pos _) (fun ω => by simp only [f0, P.even]) P.c0
      P.c0_pos P.lo cs hcs (Kd n) hK (x n) hx hsep ω
  have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  set S : Set E := (closedBall (0 : E) A)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hmem : ∀ ω : E, ω ∈ S ↔ A < ‖ω‖ := fun ω => by simp [S]
  set G : E → ℝ := fun ω => g ω * (P.p1CovC L Kd x Δ).gD n ω
  have hGm : Measurable G := hgm.mul (P1CovData.measurable_gD _ n)
  have hGb : ∀ ω : E, A < ‖ω‖ → S.indicator G ω ≤ (Cg * Ck * Kp * P.C0) * ‖ω‖ ^ (-s) := by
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
    calc G ω ≤ (Cg * (1 + ‖ω‖) ^ p) * (P.f0 ω * (Ck * Kp)) :=
          mul_le_mul (hgb ω hω) (hgD ω) (hgD0 ω) (by positivity)
      _ ≤ (Cg * (1 + ‖ω‖) ^ p) * ((P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) * (Ck * Kp)) := by
          gcongr; exact P.hi ω
      _ = (Cg * Ck * Kp * P.C0) * ((1 + ‖ω‖) ^ p * (1 + ‖ω‖) ^ (-(2 * P.β0))) := by ring
      _ ≤ _ := by gcongr
  have h := tail_int hd1 (s := s) (by linarith) hA0 (Cst := Cg * Ck * Kp * P.C0) (by positivity)
    (h := S.indicator G) (hGm.indicator hS).aestronglyMeasurable
    (fun ω => by by_cases hω : ω ∈ S <;> simp [hω, G, mul_nonneg (hg0 ω) (hgD0 ω)])
    (fun ω hω => by rw [indicator_of_notMem (by rw [hmem]; exact not_lt.2 hω)]) hGb
  refine ⟨(integrable_indicator_iff hS).1 h.1, ?_⟩
  rw [← integral_indicator hS]
  refine h.2.trans (le_of_eq ?_)
  simp only [Ct, V]
  field_simp

/-- The centred envelope is at most `c_ₐ(1 + log(1+|ω|))`, `c_β = 1 + |Lₙ|`, `c_ₐ = 1` otherwise (`w ≤ 1`), and on
`{|ω| ≤ A}` at most `1 + log(1+A) + |Lₙ|` for `β` and `1` otherwise. -/
lemma menvC_le (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1) (L : ℕ → ℝ) (n : ℕ)
    (a : Fin q) (ω : E) :
    P.menvC w L n a ω ≤ (if a = P.iβ then 1 + |L n| else 1) * (1 + Real.log (1 + ‖ω‖)) ∧
      ∀ A : ℝ, ‖ω‖ ≤ A → P.menvC w L n a ω ≤ if a = P.iβ then 1 + Real.log (1 + A) + |L n| else 1 := by
  have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hβ : 1 + |Real.log (1 + ‖ω‖) - L n| ≤ 1 + Real.log (1 + ‖ω‖) + |L n| := by
    have := abs_sub (Real.log (1 + ‖ω‖)) (L n)
    rw [abs_of_nonneg hl0] at this; linarith
  unfold menvC
  by_cases haτ : a = P.iτ
  · subst haτ
    simp only [ite_true, P.τβ, ite_false, one_mul]
    exact ⟨by linarith, fun _ _ => le_rfl⟩
  · by_cases haβ : a = P.iβ
    · subst haβ
      simp only [haτ, ite_false, ite_true]
      refine ⟨hβ.trans (by nlinarith [abs_nonneg (L n)]), fun A hA => hβ.trans ?_⟩
      have := Real.log_le_log (by linarith [norm_nonneg ω]) (by linarith : 1 + ‖ω‖ ≤ 1 + A)
      linarith
    · simp only [haτ, haβ, ite_false, one_mul]
      exact ⟨(hw1 a ω).trans (by linarith), fun _ _ => hw1 a ω⟩

/-- `Dℓ_{θ,η}(v)f_{θ,η} ∈ L¹` at every `(θ,η)` (local domination). -/
lemma integrable_Dℓ_mul_exp_at (θ : Fin q → ℝ) (η : P2Vec r) (v : Fin q → ℝ) :
    Integrable fun ω : E => P.Dℓ θ η ω v * Real.exp (P.ℓ θ η ω) := by
  obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom θ η
  have hK0 : 0 ≤ K := by
    have := (Real.exp_pos (P.ℓ θ η 0)).le.trans (hK θ (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ((((integrable_logPow_mul 1 hs').const_mul K).const_mul K).const_mul (∑ i, |v i|)).mono'
    ((P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨hf, hd⟩ := hK θ (mem_ball_self hε) ω
  have hD := abs_clm_le hd v
  have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  calc |P.Dℓ θ η ω v| * Real.exp (P.ℓ θ η ω)
      ≤ ((∑ i, |v i|) * (K * (1 + Real.log (1 + ‖ω‖)))) * (K * (1 + ‖ω‖) ^ (-s')) :=
        mul_le_mul hD hf (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg hK0 hl0))
    _ = _ := by ring

lemma DrC_meas_at (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : P2Vec r) :
    Measurable fun ω : E => P.DrC L Δ n u η ω (Pi.single a 1) := by
  simp_rw [P.DrC_single_eta]
  exact ((Real.measurable_exp.comp (P.meas _ _)).div P.f0_meas).mul
    (((P.measD _ _ a).add measurable_const).const_mul _)

/-- `|∂_{u_a}r_{u,η}|·D_n ∈ L¹` at every `(n,u,η)`. -/
lemma DrC_abs_gD_int (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (a : Fin q) (u : Fin q → ℝ) (η : P2Vec r) :
    Integrable fun ω => |P.DrC L Δ n u η ω (Pi.single a 1)| * (P.p1CovC L Kd x Δ).gD n ω := by
  refine (P.p1CovC L Kd x Δ).integrable_mul_gD n (P.DrC_meas_at L Δ n a u η).abs.aestronglyMeasurable ?_
  set θ := P.cptN L Δ n u
  have h1 := (P.integrable_Dℓ_mul_exp_at θ η (Pi.single a 1)).abs.const_mul |Δ n a|
  have h2 := (P.integrable_exp θ η).const_mul (|Δ n a| * |if a = P.iβ then 2 * L n else 0|)
  refine (h1.add h2).mono' ((P.DrC_meas_at L Δ n a u η).abs.mul P.f0_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  simp only [p1CovC_f0, Pi.add_apply]
  rw [P.DrC_single_eta, Real.norm_eq_abs, abs_mul, abs_abs]
  have hf : 0 < P.f0 ω := Real.exp_pos _
  have hpos := Real.exp_pos (P.ℓ θ η ω)
  set X := Δ n a * (P.Dℓ θ η ω (Pi.single a 1) + (if a = P.iβ then 2 * L n else 0))
  have key : |Real.exp (P.ℓ θ η ω) / P.f0 ω * X| * |P.f0 ω| = Real.exp (P.ℓ θ η ω) * |X| := by
    rw [abs_mul, abs_of_pos (div_pos hpos hf), abs_of_pos hf]
    field_simp
  rw [key, abs_mul (P.Dℓ θ η ω (Pi.single a 1)), abs_of_pos hpos]
  have h3 : |X| ≤ |Δ n a| * (|P.Dℓ θ η ω (Pi.single a 1)| + |if a = P.iβ then 2 * L n else 0|) := by
    simp only [X]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  nlinarith [abs_nonneg (Δ n a)]

/-- **(P), balls**: if `Θ_c` contains a ball around `ϑ₀`, `Δₙ → 0`, `Δₙ_βLₙ → 0` and `T|Δₙ_β| ≤ bₙ` eventually for
every `T`, then `𝒰ₙ` eventually contains every ball `{|u| ≤ T}`. -/
theorem balls_calU (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    (hΘρ : ball P.ϑ0 ρ ⊆ Θc) (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0)) (b : ℕ → ℝ)
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n P.iβ| ≤ b n) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n := by
  filter_upwards [P.cptN_near L Δ hΔ hβL T ρ hρ, hbΔ T] with n hn hb u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  refine ⟨hΘρ (hn u hu'), ?_⟩
  have h1 : |u P.iβ| ≤ T := ((norm_le_pi_norm u P.iβ).trans hu').trans' (le_of_eq (Real.norm_eq_abs _).symm)
  rw [abs_mul]
  calc |Δ n P.iβ| * |u P.iβ| ≤ |Δ n P.iβ| * T := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = T * |Δ n P.iβ| := mul_comm _ _
    _ ≤ b n := hb

/-- The band bound of the centred envelope: `1 + log(1+Aₙ) + |Lₙ|` for `β`, `1` otherwise. -/
def mband (L : ℕ → ℝ) (Atr : ℕ → ℝ) (n : ℕ) (a : Fin q) : ℝ :=
  if a = P.iβ then 1 + Real.log (1 + Atr n) + |L n| else 1

lemma Δ_mband_tendsto (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0)) (a : Fin q) :
    Tendsto (fun n => |Δ n a| * P.mband L Atr n a) atTop (𝓝 0) := by
  unfold mband
  by_cases ha : a = P.iβ
  · subst ha; simpa using hΔβ
  · simp only [ha, ite_false, mul_one]
    simpa using (hΔ a).abs

/-- `|Δₙₐ|c_ₐ → 0` (`c_β = 1 + |Lₙ|`, `c_ₐ = 1` otherwise), for `Aₙ ≥ 1` eventually. -/
lemma Δ_cβ_tendsto (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0)) (a : Fin q) :
    Tendsto (fun n => |Δ n a| * (if a = P.iβ then 1 + |L n| else 1)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity))
    ?_ (P.Δ_mband_tendsto L Δ Atr hΔ hΔβ a)
  filter_upwards [hA1] with n hn
  unfold mband
  split_ifs
  · have : 0 ≤ Real.log (1 + Atr n) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · exact le_rfl

/-- **(F2) for the noiseless β-model** (truncated `L²` route, `hF2_tr`) on `H`: under `QuNearF`, with the balls of
(P) in `𝒰ₙ`, `Δₙ → 0`, `|Δₙ_β|(1 + log(1+Aₙ) + |Lₙ|) → 0`, `0 ≤ bₙ ≤ b̄`, `bₙlog(1+Aₙ) ≤ B_b`, some `δ > 0` with
`2β₀ − (2b̄ + δ) > d`, and the rate `K^{2β₀/d}Aₙ^{d−(2β₀−2b̄−δ)} → 0`: `σ(∂_{u_a}R_{u,η}) → 0` uniformly on
`|u| ≤ T`, `η ∈ H`. -/
theorem nlbetaN_hF2 (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH)
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - (2 * bbar + δ))
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) *
      Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ)))) atTop (𝓝 0))
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ P.calU L Δ Θc b n)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔβ : Tendsto (fun n => |Δ n P.iβ| * (1 + Real.log (1 + Atr n) + |L n|)) atTop (𝓝 0))
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    HF2 ((P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) D2rE Me (P.calU L Δ Θc b) H kl₁ kl₂) H := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le hd L Kd x Δ hcs (by positivity : (0:ℝ) ≤ 2 * bbar + δ) hs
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
        (Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ))))))
        atTop (𝓝 0) := fun a => by
      simpa using ((P.Δ_cβ_tendsto L Δ Atr hA1 hΔ hΔβ a).const_mul c1).mul (hrate.const_mul Ct)
    have hev : ∀ᶠ n in atTop, ∀ a, (c1 * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))) *
        (Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - (2 * bbar + δ))))) ≤ ε := by
      rw [eventually_all]; intro a; exact (hlim a).eventually (ge_mem_nhds hε)
    filter_upwards [hball T, hbn, hA1, hev] with n hbn' hbnb hA hevn u hu η hη a
    have huU := hbn' (by simpa using hu)
    have hcβ0 : 0 ≤ |Δ n a| * (if a = P.iβ then 1 + |L n| else 1) :=
      mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    have ht := htail Wh n (hK n) (hx n) (hsep n) (Atr n) hA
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

/-! ### (F4) on the near region -/

/-- The tail lintegral against `μ_T` is the real tail integral against `D_n` (nonnegative integrable symbols). -/
lemma lintegral_μT_eq (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (n : ℕ) {g : E → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hgm : Measurable g)
    {S : Set E} (hS : MeasurableSet S) (hint : IntegrableOn (fun ω => g ω * (P.p1CovC L Kd x Δ).gD n ω) S) :
    ∫⁻ ω in S, ENNReal.ofReal (g ω) ∂(P.p1CovC L Kd x Δ).μT n =
      ENNReal.ofReal (∫ ω in S, g ω * (P.p1CovC L Kd x Δ).gD n ω) := by
  have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => mul_nonneg (hg0 ω) (hgD0 ω))]
  show ∫⁻ ω in S, ENNReal.ofReal (g ω) ∂(volume.withDensity ((P.p1CovC L Kd x Δ).DT n)) = _
  rw [restrict_withDensity hS]
  rw [show (fun ω => ENNReal.ofReal (g ω)) = ENNReal.ofReal ∘ g from rfl,
    lintegral_withDensity_eq_lintegral_mul _ ((P.p1CovC L Kd x Δ).measurable_DT n)
    (ENNReal.measurable_ofReal.comp hgm)]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply, P1CovData.DT, Function.comp]
  rw [← ENNReal.ofReal_mul (P1CovData.gramDens_nonneg Wh n ω), mul_comm]
  rfl

lemma measurable_menvC (w : Fin q → E → ℝ) (hwm : ∀ j, Measurable (w j)) (L : ℕ → ℝ) (n : ℕ) (a : Fin q) :
    Measurable (P.menvC w L n a) := by
  unfold menvC
  split_ifs
  · exact measurable_const
  · exact measurable_const.add (((Real.measurable_log.comp (measurable_const.add measurable_norm)).sub
      measurable_const).abs)
  · exact hwm a

lemma measurable_MeC (w : Fin q → E → ℝ) (hwm : ∀ j, Measurable (w j)) (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ)
    (b : ℕ → ℝ) (Cs : ℝ) (n : ℕ) (a : Fin q) : Measurable (P.MeC w L Δ b Cs n a) := by
  unfold MeC
  exact ((P.measurable_menvC w hwm L n a).const_mul _).const_mul _ |>.mul
    ((measurable_const.add measurable_norm).pow_const _)

/-- `M_a = C_*(|Δₐ|mₐ)(1+|ω|)^{2bₙ} ≤ C_*(1+δ⁻¹)|Δₐ|c_ₐ·(1+|ω|)^{2bₙ+δ}` at every frequency. -/
lemma MeC_le (w : Fin q → E → ℝ) (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1) (L : ℕ → ℝ)
    (Δ : ℕ → Fin q → ℝ) (b : ℕ → ℝ) {Cs δ : ℝ} (hCs : 0 ≤ Cs) (hδ : 0 < δ) (n : ℕ) (a : Fin q) (ω : E) :
    0 ≤ P.MeC w L Δ b Cs n a ω ∧ P.MeC w L Δ b Cs n a ω ≤
      (Cs * (1 + δ⁻¹) * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))) * (1 + ‖ω‖) ^ (2 * b n + δ) := by
  have hm := (P.menvC_le w hw0 hw1 L n a ω).1
  have hm0 := P.menvC_nonneg w hw0 L n a ω
  have hlog := one_add_log_le δ hδ ‖ω‖ (norm_nonneg ω)
  have hpos : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hcβ : 0 ≤ (if a = P.iβ then 1 + |L n| else 1 : ℝ) := by split_ifs <;> positivity
  have hp : (1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ δ = (1 + ‖ω‖) ^ (2 * b n + δ) := (Real.rpow_add hpos _ _).symm
  have he : 0 ≤ (1 + ‖ω‖) ^ (2 * b n) := by positivity
  refine ⟨by unfold MeC; positivity, ?_⟩
  unfold MeC
  calc Cs * (|Δ n a| * P.menvC w L n a ω) * (1 + ‖ω‖) ^ (2 * b n)
      ≤ Cs * (|Δ n a| * ((if a = P.iβ then 1 + |L n| else 1) * ((1 + δ⁻¹) * (1 + ‖ω‖) ^ δ))) *
          (1 + ‖ω‖) ^ (2 * b n) := by
        gcongr
        exact hm.trans (mul_le_mul_of_nonneg_left hlog hcβ)
    _ = (Cs * (1 + δ⁻¹) * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))) *
          ((1 + ‖ω‖) ^ (2 * b n) * (1 + ‖ω‖) ^ δ) := by ring
    _ = _ := by rw [hp]

/-- **(F4) for the noiseless β-model** (truncated `L²` route, `hF4_tr_prod`), envelope `MeC`: from the eigenvalue
bound of `Γₙ` and the (V3) clauses `∫(|Δₐ|mₐ)²dμ_T ≤ C`, `∫(|Δₐ|mₐ)⁴dμ_T → 0` (`pa-lem:verify`(iii) and the
moment clause; inputs), with `Δₙ → 0`, `|Δₙ_β|(1 + log(1+Aₙ) + |Lₙ|) → 0` (the sup clause, derived), the band
`Aₙ → ∞`, `bₙlog(1+Aₙ) ≤ B_b`, and the tails of `M_a²`, `M_a⁴` (derived from `lem:tr-sigma`(b),(d) under the rate
`K^{2β₀/d}Aₙ^{d−(2β₀−4(2b̄+δ))} → 0`, `2β₀ − 4(2b̄+δ) > d`). -/
theorem nlbetaN_hF4 (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {w : Fin q → E → ℝ} (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1)
    (hwm : ∀ j, Measurable (w j))
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {Cs : ℝ} (hCs : 0 ≤ Cs)
    {cs : ℝ} (hcs : 0 < cs) (hx : ∀ n, Function.Injective (x n)) (hK : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {bbar δ : ℝ} (hbbar : 0 ≤ bbar) (hδ : 0 < δ)
    (hs : (d : ℝ) < 2 * P.β0 - 4 * (2 * bbar + δ))
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA : Tendsto Atr atTop atTop) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, b n * Real.log (1 + Atr n) ≤ Bb)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) *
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
  obtain ⟨Ct, hCt, htail⟩ := P.tail_gD_le hd L Kd x Δ hcs (by positivity : (0:ℝ) ≤ pbar) hs
  set G : ℕ → Fin q → ℝ := fun n a => Cs * (1 + δ⁻¹) * (|Δ n a| * (if a = P.iβ then 1 + |L n| else 1))
  have hG0 : ∀ n a, 0 ≤ G n a := fun n a => by
    have : 0 ≤ (if a = P.iβ then 1 + |L n| else 1 : ℝ) := by split_ifs <;> positivity
    positivity
  have hGt : ∀ a, Tendsto (fun n => G n a) atTop (𝓝 0) := fun a => by
    simpa [G] using (P.Δ_cβ_tendsto L Δ Atr hA1 hΔ hΔβ a).const_mul (Cs * (1 + δ⁻¹))
  set rate := fun n => Ct * ((Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar)))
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
    have ht := htail Wh n (hK n) (hx n) (hsep n) (Atr n) hA' (fun ω => P.MeC w L Δ b Cs n a ω ^ k)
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

/-! ### (F5) and (P) -/

/-- **(V1), density bound** for the noiseless model (`gd-lem:christ`): for designs of distinct points in a bounded
set, `D_n = k_{T_n}f₀ ≤ C₀` uniformly in `n` (the ratio bound `f₀(ω) ≤ (C₀/c₀)(1+|ζ|)^{2β₀}f₀(ω−ζ)` follows from the
two-sided power bound). -/
theorem nlbetaN_dens (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {D : Set E} (hD : Bornology.IsBounded D) (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀ := by
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hβ0 : 0 ≤ P.β0 := by have := P.dim_lt; have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine (P.p1CovC L Kd x Δ).dens_of_christ hD (P.C0 / P.c0) (2 * P.β0) (div_nonneg P.C0_pos.le P.c0_pos.le)
    (fun ω ζ => ?_) (fun ω => by simp only [p1CovC_f0, f0, P.even]) hx hxD
  simp only [p1CovC_f0, f0]
  have h1 := P.hi ω
  have h2 := P.lo (ω - ζ)
  have hpos1 : (0:ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hpos2 : (0:ℝ) < 1 + ‖ω - ζ‖ := by linarith [norm_nonneg (ω - ζ)]
  have hpos3 : (0:ℝ) < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have htri : 1 + ‖ω - ζ‖ ≤ (1 + ‖ζ‖) * (1 + ‖ω‖) := by
    have := norm_sub_le ω ζ
    nlinarith [norm_nonneg ω, norm_nonneg ζ, mul_nonneg (norm_nonneg ω) (norm_nonneg ζ)]
  have hk : (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ (1 + ‖ζ‖) ^ (2 * P.β0) * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0)) := by
    rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos2 _), inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hpos1 _),
      ← Real.mul_rpow hpos3.le hpos1.le]
    exact Real.rpow_le_rpow hpos2.le htri (by linarith)
  have hc0 := P.c0_pos
  calc Real.exp (P.ℓ P.ϑ0 P.η0 ω) ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) := h1
    _ ≤ P.C0 * ((1 + ‖ζ‖) ^ (2 * P.β0) * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) :=
        mul_le_mul_of_nonneg_left hk P.C0_pos.le
    _ = P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * (P.c0 * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) := by
        field_simp
    _ ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * Real.exp (P.ℓ P.ϑ0 P.η0 (ω - ζ)) := by
        have : 0 ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) :=
          mul_nonneg (div_nonneg P.C0_pos.le hc0.le) (by positivity)
        gcongr

/-- **(P), cubes**: if the near set `Θ_n` keeps a margin `ρ` inside `Θ_c` (`ball θ ρ ⊆ Θ_c` for `θ ∈ Θ_n`), the
cut grows by `|Δₙ_β|` (`b'ₙ + |Δₙ_β| ≤ bₙ`) and `maxₐ|Δₙₐ| + 2|Δₙ_βLₙ| < ρ`, then the unit cubes meeting
`Uₙ = 𝒰ₙ(Θ_n, b')` lie in `𝒰ₙ(Θ_c, b)` (`Uₙ⁺ ⊆ 𝒰ₙ`). -/
theorem cubeHull_calU (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θn Θc : Set (Fin q → ℝ)} {ρ : ℝ}
    (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc) (b b' : ℕ → ℝ) (n : ℕ) (hb : b' n + |Δ n P.iβ| ≤ b n)
    (hΔ : ∀ a, |Δ n a| + 2 * |Δ n P.iβ * L n| < ρ) :
    cubeHull (P.calU L Δ Θn b' n) ⊆ P.calU L Δ Θc b n := by
  rintro z ⟨k, hz, y, ⟨hy, hyb⟩, hyk⟩
  have hd : ∀ i, |z i - y i| ≤ 1 := fun i => by
    rw [abs_le]; constructor <;> linarith [(hz i).1, (hz i).2, (hyk i).1, (hyk i).2]
  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) (hΔ P.iβ)
  refine ⟨hmargin _ hy ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
    intro a
    rw [Real.norm_eq_abs]
    simp only [cptN, Pi.sub_apply, Pi.add_apply, P.cclm_coord]
    have e : P.ϑ0 a + (Δ n a * z a + if a = P.iτ then 2 * L n * (Δ n P.iβ * z P.iβ) else 0) -
        (P.ϑ0 a + (Δ n a * y a + if a = P.iτ then 2 * L n * (Δ n P.iβ * y P.iβ) else 0)) =
        Δ n a * (z a - y a) + if a = P.iτ then 2 * (Δ n P.iβ * L n) * (z P.iβ - y P.iβ) else 0 := by
      split_ifs <;> ring
    rw [e]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hΔ a)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hd a)
    · split_ifs
      · rw [abs_mul, abs_mul, abs_two]
        nlinarith [hd P.iβ, abs_nonneg (Δ n P.iβ * L n), abs_nonneg (z P.iβ - y P.iβ)]
      · simp only [abs_zero]; positivity
  · have e : Δ n P.iβ * z P.iβ = Δ n P.iβ * y P.iβ + Δ n P.iβ * (z P.iβ - y P.iβ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_of_le_one_right (abs_nonneg (Δ n P.iβ)) (hd P.iβ)
    rw [abs_mul (Δ n P.iβ) (z P.iβ - y P.iβ)]
    linarith

end NlBetaFamily

end MLEJets.NlBeta
