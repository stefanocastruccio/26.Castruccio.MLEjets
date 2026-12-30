import MLEJets.NlBetaLower
import MLEJets.Constr3LowerGen

/-!
# `cor:verify`(d), unknown smoothness: the noiseless model with the smoothness as a coordinate, centred coordinates

Paper: `supp/part1.tex` l.254-259 (`cor:verify`(d), "With unknown smoothness […] in centred coordinates"),
`prop:quorders` l.613-616 ("the score symbols satisfy […] with the smoothness unknown, Assumption `ass:nlbeta`(i)–(ii)
in the coordinates centred at `L = (1/d)log n`"), `prop:qumle` l.656-660; `supp/part2.tex` l.537-545 (centred
coordinates `τ^c = τ − 2(β−β₀)L`, centred score `s^c_β = ∂_βlog f₀ + 2L`, `ass:nlbeta`(i)).

The family is the general `NlBetaFamily` (any log-density `ℓ_{ϑ,η}` with `∂_τℓ = 1`, the smoothness coordinate `β`
with `|∂_βℓ₀ + 2log(1+|ω|)| ≤ C`, two-sided power bounds `f₀ ≍ (1+|ω|)^{-2β₀}`, `2β₀ > d`, local domination with a
logarithmic score envelope); it is not restricted to Matérn. Here it is put **without noise** on an arbitrary design,
in centred coordinates at arbitrary centring scales `Lₙ` and normings `Δₙ`:

* `cclm L δ`: the linear map `v ↦ uncentreCLM_L(δ∘v)` (`= cmap`), `cptN`: `ϑ(n,u) = ϑ₀ + cclm_{Lₙ}(Δₙ)u`, which is
  `uncentre_{Lₙ}(ϑ₀ + Δₙu)` (`cptN_eq_uncentre`: the raw parameter of the centred point `ϑ₀^c + Δₙu`).
* **`p1CovC`**: the noiseless model as `P1CovData` (`F n u η = f_{ϑ(n,u),η}`, `f₀ = f_{ϑ₀,η₀}`).
* **`DrC`**: the `u`-derivative of `r = F/f₀ − 1`; **`hasFDerivAt_r`**: it is the Fréchet derivative, at every
  `(n,u,η,ω)`. So `(p1CovC).toCovData … DrC` is the Gaussian experiment of the noiseless data in centred
  coordinates, and its `info` the Fisher information `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` (with `Σ'ₐ = Σ[∂_{u_a}r f₀]`).
* **`sv_DrC`**: at the truth the symbol of a direction `v` is the centred score `s_{Δ∘v}` (`symb`), so with `Δ = 1`
  `s_v = (v_τ + 2v_βLₙ) + Σ_{b≠τ} v_b s_b` (`symb_eq_split`): `τ^c` has score `1`, `β` the centred score `s_β + 2Lₙ`.
* `integrable_Dℓ_mul_exp`, `DrC_meas`, `DrC_int`: the measurability and integrability inputs of the trace and
  lower-bound machinery (`quad_info_eq_hs`, `constr3_pb_lower_gen`).
* **`nlbetaN_pb_lower`**: `eq:pb-lower` for Construction 3 on this model (any split `s_v = c + g'`, any envelope
  system), i.e. `constr3_pb_lower_gen` with the inputs discharged.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The centring-and-scaling map `v ↦ uncentreCLM_L(δ∘v)` as a continuous linear map. -/
def cclm (L : ℝ) (δ : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) L).comp
    (ContinuousLinearMap.pi fun a => δ a • ContinuousLinearMap.proj a)

lemma cclm_apply (L : ℝ) (δ v : Fin q → ℝ) : P.cclm L δ v = cmap P.iτ P.iβ L δ v := by
  simp only [cclm, cmap, ContinuousLinearMap.comp_apply]
  congr 1

/-- The centred point of the noiseless model: `ϑ(n,u) = ϑ₀ + uncentreCLM_{Lₙ}(Δₙ∘u)`. -/
def cptN (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) : Fin q → ℝ :=
  P.ϑ0 + P.cclm (L n) (Δ n) u

/-- **The centred point is the raw point of the centred coordinates `ϑ₀^c + Δₙu`**:
`ϑ(n,u) = uncentre_{Lₙ}(ϑ₀ + Δₙ∘u)`, i.e. `τ = τ^c + 2(β−β₀)Lₙ` (`supp/part2.tex` l.543). -/
theorem cptN_eq_uncentre (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) :
    P.cptN L Δ n u = uncentre P.iτ P.iβ P.β0 (L n) (P.ϑ0 + fun a => Δ n a * u a) := by
  rw [cptN, cclm_apply]
  exact cpt_eq_uncentre P.iτ P.iβ P.ϑ0 P.β0_eq (L n) (Δ n) u

lemma cptN_zero (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) : P.cptN L Δ n 0 = P.ϑ0 := by
  simp [cptN]

/-- **The noiseless model in centred coordinates** on the design `x`: `F n u η = f_{ϑ(n,u),η}`. -/
def p1CovC (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    Bridge.P1CovData q (P2Vec r) d where
  K := K
  x := x
  η0 := P.η0
  F n u η ω := Real.exp (P.ℓ (P.cptN L Δ n u) η ω)
  f0 := P.f0
  F_zero n := by funext ω; simp [cptN_zero, f0]
  f0_pos ω := Real.exp_pos _
  f0_meas := P.f0_meas
  F_int n u η := P.integrable_exp _ η
  F_meas n u η := Real.measurable_exp.comp (P.meas _ _)

@[simp] lemma p1CovC_η0 (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    (P.p1CovC L K x Δ).η0 = P.η0 := rfl

@[simp] lemma p1CovC_f0 (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    (P.p1CovC L K x Δ).f0 = P.f0 := rfl

lemma p1CovC_pos (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) :
    ∀ n u η ω, 0 < (P.p1CovC L K x Δ).F n u η ω := fun _ _ _ _ => Real.exp_pos _

/-- **The `u`-derivative of `r = F/f₀ − 1`**: `(f_{ϑ(n,u),η}/f₀)·Dℓ_{ϑ(n,u),η}∘cclm_{Lₙ}(Δₙ)`. -/
def DrC (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) : ℕ → (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] ℝ) :=
  fun n u η ω => (Real.exp (P.ℓ (P.cptN L Δ n u) η ω) / P.f0 ω) •
    (P.Dℓ (P.cptN L Δ n u) η ω).comp (P.cclm (L n) (Δ n))

/-- **`DrC` is the Fréchet derivative of `r_{u,η}(ω) = f_{ϑ(n,u),η}(ω)/f₀(ω) − 1` in `u`.** -/
theorem hasFDerivAt_r (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (u : Fin q → ℝ) (η : P2Vec r) (ω : E) :
    HasFDerivAt (fun u' => (P.p1CovC L K x Δ).F n u' η ω / (P.p1CovC L K x Δ).f0 ω - 1)
      (P.DrC L Δ n u η ω) u := by
  have hc : HasFDerivAt (fun u' => P.cptN L Δ n u') (P.cclm (L n) (Δ n)) u := by
    have := (P.cclm (L n) (Δ n)).hasFDerivAt (x := u)
    simpa [cptN] using this.const_add P.ϑ0
  have hl := (P.d1 (P.cptN L Δ n u) η ω).comp u hc
  have he := hl.exp
  have hd := (he.mul_const (P.f0 ω)⁻¹).sub_const 1
  have hfun : (fun u' => (P.p1CovC L K x Δ).F n u' η ω / (P.p1CovC L K x Δ).f0 ω - 1) =
      fun u' => Real.exp (((fun t => P.ℓ t η ω) ∘ P.cptN L Δ n) u') * (P.f0 ω)⁻¹ - 1 := by
    funext u'; simp [p1CovC, div_eq_mul_inv]
  rw [hfun]
  convert hd using 1
  ext v
  simp [DrC, div_eq_mul_inv]
  ring

/-- `Dℓ_{ϑ₀,η}(w)f_{ϑ₀,η} ∈ L¹` for every direction `w` and every `η`. -/
lemma integrable_Dℓ_mul_exp (η : P2Vec r) (w : Fin q → ℝ) :
    Integrable fun ω : E => P.Dℓ P.ϑ0 η ω w * Real.exp (P.ℓ P.ϑ0 η ω) := by
  obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom P.ϑ0 η
  have hK0 : 0 ≤ K := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 η 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ((((integrable_logPow_mul 1 hs').const_mul K).const_mul K).const_mul (∑ i, |w i|)).mono'
    ((P.measurable_Dℓ _ _ _).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨hf, hd⟩ := hK P.ϑ0 (mem_ball_self hε) ω
  have hD := abs_clm_le hd w
  have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
  calc |P.Dℓ P.ϑ0 η ω w| * Real.exp (P.ℓ P.ϑ0 η ω)
      ≤ ((∑ i, |w i|) * (K * (1 + Real.log (1 + ‖ω‖)))) * (K * (1 + ‖ω‖) ^ (-s')) :=
        mul_le_mul hD hf (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg hK0 hl0))
    _ = _ := by ring

lemma DrC_zero_apply (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : P2Vec r) (ω : E) (v : Fin q → ℝ) :
    P.DrC L Δ n 0 η ω v = Real.exp (P.ℓ P.ϑ0 η ω) / P.f0 ω * P.Dℓ P.ϑ0 η ω (P.cclm (L n) (Δ n) v) := by
  simp [DrC, cptN_zero]

lemma DrC_meas (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) :
    ∀ n η a, Measurable fun ω => P.DrC L Δ n 0 η ω (Pi.single a 1) := fun n η a => by
  simp_rw [P.DrC_zero_apply]
  exact ((Real.measurable_exp.comp (P.meas _ _)).div P.f0_meas).mul (P.measurable_Dℓ _ _ _)

lemma DrC_int (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) :
    ∀ n η a, Integrable fun ω => P.DrC L Δ n 0 η ω (Pi.single a 1) * P.f0 ω := fun n η a => by
  refine (P.integrable_Dℓ_mul_exp η (P.cclm (L n) (Δ n) (Pi.single a 1))).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [P.DrC_zero_apply]
  have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).ne'
  simp only [f0] at *
  field_simp

/-- **The symbol of a direction at the truth is the centred score**: `s_v = Dℓ₀(uncentreCLM_{Lₙ}(Δₙ∘v))`. -/
theorem sv_DrC (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (v : Fin q → ℝ) (ω : E) :
    Bridge.P1CovData.sv (P.DrC L Δ) n P.η0 v ω = P.symb L n (fun a => Δ n a * v a) ω := by
  simp only [Bridge.P1CovData.sv, P.DrC_zero_apply, symb, cclm_apply, cmap]
  have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).ne'
  simp only [f0]
  rw [div_self this, one_mul]

/-- With `Δ = 1`: `s_v = (v_τ + 2v_βLₙ) + Σ_{b≠τ}v_bs_b` (`τ^c` has score `1`, `β` the centred score). -/
theorem sv_DrC_one (L : ℕ → ℝ) (n : ℕ) (v : Fin q → ℝ) (ω : E) :
    Bridge.P1CovData.sv (P.DrC L (fun _ _ => 1)) n P.η0 v ω = (v P.iτ + 2 * v P.iβ * L n) +
      ∑ b ∈ Finset.univ.erase P.iτ, v b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := by
  rw [sv_DrC, P.symb_eq_split]
  simp only [one_mul]

set_option maxHeartbeats 1000000 in
/-- **`eq:pb-lower` for Construction 3 on the noiseless model with the smoothness as a coordinate**: for every
split `s_v = c + g'` of the centred symbol with an envelope system `(g', m, o)` (power and logarithmic envelopes
alike) and a Rayleigh error `d_k ≤ ε'm(k)`, `κ{(1−η)(∫_{ρ≤|ω|≤K}s_v² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv`. -/
theorem nlbetaN_pb_lower (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (hii : SlowVar P.f0) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ y, χ y ≠ 0) (c0 : Fin d → ℝ) {Lc : ℝ} (hL : 0 < Lc) (hsupp : Function.support χ ⊆ cube c0 Lc)
    {B : ℝ} (hB : ∀ y, |χ y| ≤ B) {aτ : ℝ} (ha : 2 * P.β0 + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : ((P.p1CovC L K x Δ).sub k e).Whitening) (n : ℕ) (ρ Kb R : ℝ), 0 ≤ R →
      max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1) ≤ ρ →
      ∀ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → Fin (k n) → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → (Fin (k n) ⊕ Fin M') → ℂ) (εU : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT P.f0 χ (lat Lc i.1) (lat Lc l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εU → εU ≤ 1 →
      ∀ (v : Fin q → ℝ) (c ε' : ℝ) (g' m o dk : E → ℝ), Measurable g' → Measurable m →
      Measurable o → EnvSys (latK d (2 * Real.pi / Lc) ρ Kb) g' m o Cs →
      (∀ k' ∈ latK d (2 * Real.pi / Lc) ρ Kb, dk k' ≤ ε' * m k') →
      (∀ ω, c + g' ω = P.symb L n (fun a => Δ n a * v a) ω) →
      (∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis P.f0 (x n ∘ e n) (Wh'.W n)⁻¹)
          (fun p => P.symb L n (fun a => Δ n a * v a) p.1)).map (fun y : ℝ => (y : ℂ)) *ᵥ u i)).re -
          P.symb L n (fun a => Δ n a * v a) (lcPt d (2 * Real.pi / Lc) i.1)| ≤
        ekC P.f0 χ (P.symb L n (fun a => Δ n a * v a)) (lcPt d (2 * Real.pi / Lc) i.1) +
          dk (lcPt d (2 * Real.pi / Lc) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in (closedAnnulus ρ Kb : Set E), P.symb L n (fun a => Δ n a * v a) ω ^ 2) -
            ElatC d Cc (√d * (2 * Real.pi / Lc)) ρ Kb c m o) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        2 * (v ⬝ᵥ (((P.p1CovC L K x Δ).toCovData hx (P.p1CovC_pos L K x Δ) (P.DrC L Δ)).info n P.η0 *ᵥ v)) := by
  have hsv : ∀ n v, Bridge.P1CovData.sv (P.DrC L Δ) n P.η0 v = P.symb L n (fun a => Δ n a * v a) :=
    fun n v => funext fun ω => P.sv_DrC L Δ n v ω
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, H⟩ := Part1Lower.constr3_pb_lower_gen (P.p1CovC L K x Δ) hx
    (P.p1CovC_pos L K x Δ) (P.DrC L Δ) (P.DrC_meas L Δ) (P.DrC_int L Δ) P.densityRatio_f0 hii hχ hne c0 hL
    hsupp hB ha Cs
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun k e he Wh' n ρ Kb R hR hρ M' u ut εU h1 h2 h3 h4 h5 v c ε' g' m o dk
    hg hm ho henv hdk hcg hray η hη0 hη1 => ?_⟩
  have := H k e he Wh' n ρ Kb R hR hρ M' u ut εU h1 h2 h3 h4 h5 v c ε' g' m o dk hg hm ho henv hdk
    (fun ω => by rw [p1CovC_η0, hsv]; exact hcg ω) (fun i => by rw [p1CovC_η0, hsv]; exact hray i) η hη0 hη1
  rw [p1CovC_η0, hsv] at this
  exact this

end NlBetaFamily

end MLEJets.NlBeta
