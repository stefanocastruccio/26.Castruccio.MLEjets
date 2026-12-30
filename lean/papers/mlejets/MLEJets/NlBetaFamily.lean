import MLEJets.NlBetaCentre
import MLEJets.NlBetaInfo
import MLEJets.Bridge.P2InfoJetL2
import MLEJets.Bridge.P2ScoreFamily

/-!
# `thm:part2`(c), the family with the smoothness as a coordinate, and its noisy model in centred coordinates

Paper: `supp/part2.tex`, §`sec:nuggetbeta`, `ass:nlbeta`(i) and the proof of `prop:nlbeta`(a):

> "Let `N_n = n^{1/(2β₀)}` and `L = log N_n`. The centred coordinates are `(τ^c, θ, β)`, `τ^c = τ − 2(β−β₀)L` […]
> `c(1+|ω|)^{-2β} ≤ f_{ϑ,η} ≤ C(1+|ω|)^{-2β}` with `β` the smoothness coordinate of `ϑ` […]
> *Upper bounds.* By Lemma `gd-lem:bessel`(c), `eq:tr-noisyk` and `|s^c_β| ≤ Cm_β`,
> `I_{n,ββ} ≤ C∫m_β² min{1, n(1+|ω|)^{-2β₀}} ≤ CN_n^d`, and `I_{n,τ^cτ^c} ≤ ½μ^ε_T(ℝ^d) ≤ CN_n^d`."

`P1ScoreFamily` cannot carry the smoothness: its score bound `b1` and its domination `locDom` ask for bounded scores,
while `∂_βℓ ≈ −2log|ω|`. `NlBetaFamily` keeps the paper's conditions instead:
* `∂_τℓ = 1` (`τ` is the log-scale coordinate);
* `|∂_βℓ + 2log(1+|ω|)| ≤ C_β` at the truth (Assumption F(i) for `β`);
* `c(1+|ω|)^{-2β₀} ≤ f₀ ≤ C(1+|ω|)^{-2β₀}`, `2β₀ > d`;
* local domination with a logarithmic score envelope: near every `(ϑ,η)`, `f ≤ K(1+|ω|)^{-s'}` with `s' > d` (the
  smoothness ranges over `[β₋,β₊]`, `2β₋ > d`) and `|∂ₐℓ| ≤ K(1 + log(1+|ω|))`.

Contents.
* `integrable_logPow_mul`: `(1+log(1+|ω|))^k (1+|ω|)^{-s}` is integrable for `s > d`.
* `cmap`, `cpt_eq_uncentre`: the centred perturbation `ϑ₀ + uncentreCLM_L(Δu) = uncentre_L(ϑ₀ + Δu)`.
* **`NlBetaFamily.noisyCov`**: the concrete noisy model `P2CovData (q+1) r d` in centred coordinates at the scales
  `Lₙ` (`F n u η = f_{uncentre_{Lₙ}(ϑ₀+Δₙu), η}`, noise variance as in `P1ScoreFamily.noisyCov`); every field is
  derived (domination by the mean value theorem with the logarithmic envelope).
* `noisy_dF_div`: `Δₙₐ⁻¹∂_{u_a}f = s^c_a f₀`, with `s^c_β = s_β + 2Lₙ` and `s^c_a = s_a` otherwise
  (`centred_score_β`, `centred_score_ne`).
* **`info_β_upper`, `info_τ_upper`** (`prop:nlbeta`(a), upper bounds, every design in a bounded set): with
  `Lₙ = log N_n`, `N_n = K_n^{1/(2β₀)}`, `I_{n,ββ} ≤ CN_n^d` and `I_{n,τ^cτ^c} ≤ CN_n^d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module
open MLEJets.Bridge GaussianLean.Skeleton
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Integrability of the logarithmic envelope -/

lemma one_add_log_le (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 ≤ t) :
    1 + Real.log (1 + t) ≤ (1 + δ⁻¹) * (1 + t) ^ δ := by
  have h1 : 1 ≤ 1 + t := by linarith
  have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + t) hδ
  have hp : 1 ≤ (1 + t) ^ δ := Real.one_le_rpow h1 hδ.le
  have : (1 + t) ^ δ / δ = δ⁻¹ * (1 + t) ^ δ := by rw [div_eq_inv_mul]
  nlinarith [inv_pos.2 hδ]

/-- `(1+log(1+|ω|))^k (1+|ω|)^{-s}` is integrable for `s > d`. -/
lemma integrable_logPow_mul (k : ℕ) {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable fun ω : E => (1 + Real.log (1 + ‖ω‖)) ^ k * (1 + ‖ω‖) ^ (-s) := by
  set δ : ℝ := (s - d) / (2 * (k + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hkδ : (k : ℝ) * δ < s - d := by
    rw [hδ, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    have : 0 < s - d := by linarith
    nlinarith
  have hint : Integrable fun ω : E => (1 + δ⁻¹) ^ k * (1 + ‖ω‖) ^ (-(s - k * δ)) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact (((measurable_const.add (measurable_const.add measurable_norm).log).pow_const k).mul
      ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
  · have hn := norm_nonneg ω
    have h1 : 1 ≤ 1 + ‖ω‖ := by linarith
    have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by linarith [Real.log_nonneg h1]
    have hb := one_add_log_le δ hδ0 ‖ω‖ hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 + Real.log (1 + ‖ω‖)) ^ k * (1 + ‖ω‖) ^ (-s)
        ≤ ((1 + δ⁻¹) * (1 + ‖ω‖) ^ δ) ^ k * (1 + ‖ω‖) ^ (-s) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hb k) (by positivity)
      _ = (1 + δ⁻¹) ^ k * ((1 + ‖ω‖) ^ ((k : ℝ) * δ) * (1 + ‖ω‖) ^ (-s)) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ δ), ← Real.rpow_mul (by linarith), mul_comm δ]; ring
      _ = (1 + δ⁻¹) ^ k * (1 + ‖ω‖) ^ (-(s - k * δ)) := by
          rw [← Real.rpow_add (by linarith)]; congr 2; ring

/-! ### The centred perturbation -/

section CMap

variable {q : ℕ} (iτ iβ : Fin q)

/-- The centred perturbation `v ↦ uncentreCLM_L(δ∘v)`. -/
def cmap (L : ℝ) (δ v : Fin q → ℝ) : Fin q → ℝ := uncentreCLM (iτ := iτ) (iβ := iβ) L (fun a => δ a * v a)

/-- **The centred local point is the raw point of the centred coordinates**:
`ϑ₀ + uncentreCLM_L(δ∘v) = uncentre_L(ϑ₀ + δ∘v)` when `ϑ₀` has smoothness `β₀`. -/
theorem cpt_eq_uncentre {β₀ : ℝ} (ϑ₀ : Fin q → ℝ) (h0 : ϑ₀ iβ = β₀) (L : ℝ) (δ v : Fin q → ℝ) :
    ϑ₀ + cmap iτ iβ L δ v = uncentre iτ iβ β₀ L (ϑ₀ + fun a => δ a * v a) := by
  rw [cmap, uncentreCLM_apply]
  ext a
  simp only [uncentre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
  ring

lemma cmap_smul_single (L : ℝ) (δ : Fin q → ℝ) (t : ℝ) (a : Fin q) :
    cmap iτ iβ L δ (t • Pi.single a 1) = t • (δ a • uncentreCLM (iτ := iτ) (iβ := iβ) L (Pi.single a 1)) := by
  rw [cmap, ← map_smul, ← map_smul]
  congr 1
  ext i
  by_cases h : i = a
  · subst h; simp [mul_comm]
  · simp [Pi.single_apply, h]

lemma cmap_zero (L : ℝ) (δ : Fin q → ℝ) : cmap iτ iβ L δ 0 = 0 := by
  have : (fun a => δ a * (0 : Fin q → ℝ) a) = 0 := by ext; simp
  rw [cmap, this, map_zero]

end CMap

/-! ### The family -/

/-- **A spectral family with the smoothness as a coordinate** (`ass:nlbeta`(i) at the truth, with local domination):
`f_{ϑ,η} = exp ℓ_{ϑ,η}`, `τ = ϑ_{iτ}` the log scale (`∂_τℓ = 1`), `β = ϑ_{iβ}` the smoothness, truth `β₀ = ϑ₀_{iβ}`. -/
structure NlBetaFamily (q r d : ℕ) where
  ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ
  Dℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  ϑ0 : Fin q → ℝ
  η0 : P2Vec r
  iτ : Fin q
  iβ : Fin q
  τβ : iτ ≠ iβ
  β0 : ℝ
  β0_eq : ϑ0 iβ = β0
  dim_lt : (d : ℝ) < 2 * β0
  d1 : ∀ θ η ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  meas : ∀ θ η, Measurable (ℓ θ η)
  measD : ∀ θ η a, Measurable fun ω => Dℓ θ η ω (Pi.single a 1)
  even : ∀ θ η ω, ℓ θ η (-ω) = ℓ θ η ω
  c0 : ℝ
  C0 : ℝ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β0)) ≤ Real.exp (ℓ ϑ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ ϑ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β0))
  score_τ : ∀ θ η ω, Dℓ θ η ω (Pi.single iτ 1) = 1
  Cβ : ℝ
  score_β : ∀ ω, |Dℓ ϑ0 η0 ω (Pi.single iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ
  locDom : ∀ θ η, ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ ω,
    Real.exp (ℓ t η ω) ≤ K * (1 + ‖ω‖) ^ (-s') ∧ ∀ a, |Dℓ t η ω (Pi.single a 1)| ≤ K * (1 + Real.log (1 + ‖ω‖))

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma C0_pos : 0 < P.C0 := by
  have h := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).trans_le (P.hi 0)
  have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * P.β0)) := by positivity
  exact pos_of_mul_pos_left h this.le

lemma integrable_exp (θ : Fin q → ℝ) (η : P2Vec r) : Integrable fun ω : E => Real.exp (P.ℓ θ η ω) := by
  obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom θ η
  refine ((integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs')).const_mul K).mono'
    (Real.measurable_exp.comp (P.meas θ η)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (hK θ (mem_ball_self hε) ω).1

/-- `|L v| ≤ (∑|vₐ|)·K` when `|L eₐ| ≤ K` for every coordinate vector. -/
lemma abs_clm_le {L : (Fin q → ℝ) →L[ℝ] ℝ} {K : ℝ} (h : ∀ a, |L (Pi.single a 1)| ≤ K) (v : Fin q → ℝ) :
    |L v| ≤ (∑ a, |v a|) * K := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hva : (∑ b, v b • (Pi.single b 1 : Fin q → ℝ)) a = v a := by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [abs_mul, hva]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

lemma measurable_Dℓ (θ : Fin q → ℝ) (η : P2Vec r) (v : Fin q → ℝ) : Measurable fun ω => P.Dℓ θ η ω v := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.measurable_sum _ fun a _ => (P.measD θ η a).const_mul _

/-! #### The noisy model in centred coordinates -/

/-- The centred point `ϑ(n,u) = ϑ₀ + uncentreCLM_{Lₙ}(Δₙu)` (jet part of `u`). -/
def cpt (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (u : P2Vec (q + 1)) : Fin q → ℝ :=
  P.ϑ0 + cmap P.iτ P.iβ (L n) (P1ScoreFamily.jetΔ Δ n) (fun i => u (Fin.castSucc i))

/-- The centred direction of the jet coordinate `a`: `δₐ·uncentreCLM_L(eₐ)`. -/
def cdir (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (a : Fin q) : Fin q → ℝ :=
  P1ScoreFamily.jetΔ Δ n a • uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1)

lemma cpt_zero (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) : P.cpt L Δ n 0 = P.ϑ0 := by
  have : (fun i : Fin q => (0 : P2Vec (q + 1)) (Fin.castSucc i)) = 0 := by ext; simp
  rw [cpt, this, cmap_zero, add_zero]

lemma cpt_line_ne (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) {a : Fin (q + 1)} (h : a ≠ Fin.last q)
    (t : ℝ) : P.cpt L Δ n (t • EuclideanSpace.single a (1 : ℝ)) = P.ϑ0 + t • P.cdir L Δ n (a.castPred h) := by
  rw [cpt, rest_smul_single, jetRest_single_ne h, cmap_smul_single]; rfl

lemma cpt_line_last (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (t : ℝ) :
    P.cpt L Δ n (t • EuclideanSpace.single (Fin.last q) (1 : ℝ)) = P.ϑ0 := by
  rw [cpt, rest_smul_single, jetRest_single_last, smul_zero, cmap_zero, add_zero]

/-- The `u`-derivatives of the field density at `u = 0`: `∂_{u_a}f = Dℓ(cdir a) f₀` (`0` for the noise). -/
def noisyDF (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) : E → ℝ :=
  if h : a = Fin.last q then 0 else
    fun ω => P.Dℓ P.ϑ0 η ω (P.cdir L Δ n (a.castPred h)) * Real.exp (P.ℓ P.ϑ0 η ω)

lemma hasDerivAt_ray (θ v : Fin q → ℝ) (η : P2Vec r) (ω : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (P.ℓ (θ + s • v) η ω))
      (P.Dℓ (θ + t • v) η ω v * Real.exp (P.ℓ (θ + t • v) η ω)) t := by
  have hl : HasDerivAt (fun s : ℝ => θ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add θ
  have h := (P.d1 (θ + t • v) η ω).comp_hasDerivAt t hl
  have := h.exp
  simpa [mul_comm] using this

lemma noisy_hasDerivF (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) (ω : E) :
    HasDerivAt (fun t : ℝ => Real.exp (P.ℓ (P.cpt L Δ n (t • EuclideanSpace.single a (1 : ℝ))) η ω))
      (P.noisyDF L Δ n η a ω) 0 := by
  by_cases h : a = Fin.last q
  · subst h
    simp only [noisyDF, dite_true, Pi.zero_apply]
    simp_rw [P.cpt_line_last]
    exact hasDerivAt_const _ _
  · simp only [noisyDF, h, dite_false]
    simp_rw [P.cpt_line_ne L Δ n h]
    simpa using P.hasDerivAt_ray P.ϑ0 (P.cdir L Δ n (a.castPred h)) η ω 0

lemma noisy_dom (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    ∃ ε > 0, ∃ b : E → ℝ, Integrable b ∧ ∀ᵐ ω, ∀ t ∈ ball (0 : ℝ) ε,
      |Real.exp (P.ℓ (P.cpt L Δ n (t • EuclideanSpace.single a (1 : ℝ))) η ω) -
        Real.exp (P.ℓ (P.cpt L Δ n 0) η ω)| ≤ b ω * |t| := by
  by_cases h : a = Fin.last q
  · subst h
    refine ⟨1, one_pos, 0, integrable_zero _ _ _, ae_of_all _ fun ω t _ => ?_⟩
    rw [P.cpt_line_last, P.cpt_zero]; simp
  · obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom P.ϑ0 η
    set v := P.cdir L Δ n (a.castPred h)
    have hpos : 0 < ‖v‖ + 1 := by positivity
    have hK0 : 0 ≤ K := by
      have := (Real.exp_pos (P.ℓ P.ϑ0 η 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
      have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
      exact nonneg_of_mul_nonneg_left this h1
    set cv := (∑ i, |v i|) * K
    refine ⟨ε / (‖v‖ + 1), div_pos hε hpos,
      fun ω => cv * (K * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-s'))),
      ((integrable_logPow_mul 1 hs').const_mul K).const_mul cv, ae_of_all _ fun ω t ht => ?_⟩
    rw [P.cpt_line_ne L Δ n h, P.cpt_zero]
    set g : ℝ → ℝ := fun s => Real.exp (P.ℓ (P.ϑ0 + s • v) η ω)
    have hg0 : g 0 = Real.exp (P.ℓ P.ϑ0 η ω) := by simp [g]
    rw [← hg0]
    have hball : ∀ y ∈ ball (0 : ℝ) (ε / (‖v‖ + 1)), P.ϑ0 + y • v ∈ ball P.ϑ0 ε := fun y hy => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, dist_zero_right, lt_div_iff₀ hpos] at hy
      nlinarith [norm_nonneg y, norm_nonneg v]
    have hmvt := (convex_ball (0 : ℝ) (ε / (‖v‖ + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (C := cv * (K * ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-s'))))
      (fun y _ => (P.hasDerivAt_ray P.ϑ0 v η ω y).hasDerivWithinAt)
      (fun y hy => by
        obtain ⟨hf, hd⟩ := hK _ (hball y hy) ω
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
        have hD := abs_clm_le hd v
        have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
          have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
        calc |P.Dℓ (P.ϑ0 + y • v) η ω v| * Real.exp (P.ℓ (P.ϑ0 + y • v) η ω)
            ≤ ((∑ i, |v i|) * (K * (1 + Real.log (1 + ‖ω‖)))) * (K * (1 + ‖ω‖) ^ (-s')) :=
              mul_le_mul hD hf (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (mul_nonneg hK0 hl0))
          _ = cv * (K * ((1 + Real.log (1 + ‖ω‖)) * (1 + ‖ω‖) ^ (-s'))) := by simp only [cv]; ring)
      (mem_ball_self (div_pos hε hpos)) ht
    simpa [Real.norm_eq_abs, g] using hmvt

/-- **The concrete noisy model in centred coordinates** at the centring scales `Lₙ`, on a design `x` with norming
`Δ`: `F n u η = f_{uncentre_{Lₙ}(ϑ₀+Δₙu), η}` (`cpt_eq_uncentre`), `σ_ε²(u) = σ₀²exp(Δₙₑuₑ/σ₀²)`, noise coordinate
`e = Fin.last q`. -/
def noisyCov (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) : P2CovData (q + 1) r d where
  K := K
  x := x
  η0 := P.η0
  Δ := Δ
  Δ_pos := hΔ
  e := Fin.last q
  σ0sq := σ0sq
  σ0sq_pos := hσ
  F n u η ω := Real.exp (P.ℓ (P.cpt L Δ n u) η ω)
  F_nonneg n u η ω := (Real.exp_pos _).le
  F_int n u η := P.integrable_exp _ η
  F_meas n u η := (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable
  dF := P.noisyDF L Δ
  dF_meas n η a := by
    unfold noisyDF
    split_ifs with h
    · exact aestronglyMeasurable_const
    · exact ((P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
  dom n η a := P.noisy_dom L Δ n η a
  hasDerivF n η a := ae_of_all _ fun ω => P.noisy_hasDerivF L Δ n η a ω
  dF_noise n η := by simp [noisyDF]
  nv n u := σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq)
  nv_pos n u := by positivity
  nv_zero n := by simp
  nv_deriv n a := P1ScoreFamily.noisy_nv_deriv Δ hσ n a

end NlBetaFamily

end MLEJets.NlBeta
