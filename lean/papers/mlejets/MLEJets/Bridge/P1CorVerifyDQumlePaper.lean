import MLEJets.NlBetaQuV3
import MLEJets.Bridge.P1CorVerifyDQumle

/-!
# `prop:qumle` at paper level: the near region with `Δ = diag(Iₙ)^{-1/2}`, `Aₙ = Kₙ^{A₀}`, `bₙ = 2C₀/Lₙ`

Paper: `supp/part1.tex` l.656-680 (`prop:qumle`). The near region of the proof (`nlbetaN_near_hyps`, (P)
`nlbetaN_hypP`) with every rate input discharged from the hypotheses of `cor_verify_d_paper_unknown`
(`prop:quorders`, `ass:nlbeta`(i)–(ii), separated quasi-uniform designs), the norming `Δₙ = diag(Iₙ)^{-1/2}`
(`nlbetaN_norming`), the truncation band `Aₙ = Kₙ^{A₀}` (`A₀` chosen here), the cuts `b'ₙ = C₀/Lₙ` (`Uₙ`, the image of
`Θ_near`) and `bₙ = 2C₀/Lₙ` (`𝒰ₙ`), and (V3) (`nlbetaN_V3`):

* `rate_pow`, `log_band_le`, `wP_measurable`: real helpers;
* **`nlbetaN_near_paper`**: (F1)–(F5), (E), (N), (B) on `𝒰ₙ × H` and (P), for `Δ = diag(Iₙ)^{-1/2}`, from the
  hypotheses of `cor_verify_d_paper_unknown`, `ass:F`(i)–(ii) on `Θ_c × H` with the nuisance bracket
  (`QuNearF`, `QuNearF2`), the margins `ball ϑ₀ ρ ⊆ Θ_n`, `ball θ ρ ⊆ Θ_c` (`θ ∈ Θ_n`), `Lₙ → ∞`, and the
  link `Γₙ = ΔₙIₙΔₙ` of the experiment;
* **`cor_verify_d_qumle_paper`**: `prop:qumle`'s expansion for every maximiser over `Uₙ × H₁`, given (K) on `Uₙ`,
  the far bound and `thm:lk-main` (named, see `cor_verify_d_qumle`).
* `cor_verify_all_51i_paper`: `cor_verify_all_51i` ∧ `cor_verify_d_qumle_paper`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `K^c(K^{A₀})^t → 0` for `K → ∞`, `c + A₀t < 0`. -/
lemma rate_pow {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) {c A0 t : ℝ} (hneg : c + A0 * t < 0) :
    Tendsto (fun n => K n ^ c * (K n ^ A0) ^ t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -(c + A0 * t))).comp hK
  refine h.congr' ?_
  filter_upwards [hK.eventually_gt_atTop 0] with n hn
  simp only [Function.comp, neg_neg]
  rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn]

/-- `log(1 + K^{A₀}) ≤ log 2 + A₀log K` for `K ≥ 1`, `A₀ ≥ 0`. -/
lemma log_band_le {K A0 : ℝ} (hK : 1 ≤ K) (hA0 : 0 ≤ A0) :
    Real.log (1 + K ^ A0) ≤ Real.log 2 + A0 * Real.log K := by
  have h1 : 1 ≤ K ^ A0 := Real.one_le_rpow hK hA0
  have h2 : 1 + K ^ A0 ≤ 2 * K ^ A0 := by linarith
  calc Real.log (1 + K ^ A0) ≤ Real.log (2 * K ^ A0) := Real.log_le_log (by linarith) h2
    _ = Real.log 2 + A0 * Real.log K := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]

lemma wP_measurable (γ : ℝ) : Measurable (wP (d := d) γ) :=
  (measurable_const.add measurable_norm).pow_const _

/-- `b̄ = (2β₀ − d)/20` (the cut bound used for the tails). -/
def bbarP (β0 : ℝ) (d : ℕ) : ℝ := (2 * β0 - d) / 20

/-- The band exponent `A₀ = 2β₀/(d·8b̄) + 1` (`Aₙ = Kₙ^{A₀}`). -/
def A0P (β0 : ℝ) (d : ℕ) : ℝ := 2 * β0 / (d * (8 * bbarP β0 d)) + 1

/-- The cut `C/max(Lₙ, 1)` (`= C/Lₙ` once `Lₙ ≥ 1`). -/
def cutP (C : ℝ) (L : ℕ → ℝ) (n : ℕ) : ℝ := C / max (L n) 1

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Rates of `prop:qumle`'s near region at paper level**: for `Δ = diag(Iₙ)^{-1/2}` (any norming with
`Δ_β(1 + A log K) → 0` for every `A`, `Δ ≥ 0`), `|Lₙ − log K/d| ≤ B_L`, the band `Aₙ = K^{A₀}` and the cuts
`bₙ = 2C₀/max(Lₙ,1)`, `b'ₙ = C₀/max(Lₙ,1)`: all the scalar rate inputs of `nlbetaN_near_hyps` and `nlbetaN_hypP`. -/
theorem rates_paper (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    (hK1 : ∀ n, 1 ≤ Kd n) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (Δβ : ℕ → ℝ)
    (hΔ0 : ∀ n, 0 ≤ Δβ n) (hβA : ∀ A : ℝ, Tendsto (fun n => Δβ n * (1 + A * Real.log (Kd n))) atTop (𝓝 0))
    {C0 : ℝ} (hC0 : 0 < C0) :
    (∀ n, 0 ≤ cutP (2 * C0) L n) ∧ (∀ᶠ n in atTop, cutP (2 * C0) L n ≤ bbarP P.β0 d) ∧
    0 < bbarP P.β0 d ∧
    (d : ℝ) < 2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d) ∧
    Tendsto (fun n => (Kd n : ℝ) ^ A0P P.β0 d) atTop atTop ∧
    (∀ n, cutP (2 * C0) L n * Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) ≤
      2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))) ∧
    Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * ((Kd n : ℝ) ^ A0P P.β0 d) ^
      ((d : ℝ) - (2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)))) atTop (𝓝 0) ∧
    Tendsto (fun n => |Δβ n| * (1 + Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) + |L n|)) atTop (𝓝 0) ∧
    Tendsto (fun n => Δβ n * L n) atTop (𝓝 0) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, T * |Δβ n| ≤ cutP C0 L n) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβd : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hbb : 0 < bbarP P.β0 d := by unfold bbarP; linarith
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  have hA0 : 1 ≤ A0P P.β0 d := by
    unfold A0P; have : 0 ≤ 2 * P.β0 / (d * (8 * bbarP P.β0 d)) := by
      apply div_nonneg (by linarith) (by positivity)
    linarith
  have hlogK : ∀ n, 0 ≤ Real.log (Kd n) := fun n => Real.log_nonneg (by exact_mod_cast hK1 n)
  have hLabs : ∀ n, |L n| ≤ Real.log (Kd n) / d + BL := fun n => by
    have := abs_sub_abs_le_abs_sub (L n) (Real.log (Kd n) / d)
    rw [abs_of_nonneg (div_nonneg (hlogK n) hdR.le)] at this
    linarith [hL n]
  -- the cut tends to zero
  have hLinf : Tendsto L atTop atTop := by
    have h1 : Tendsto (fun n => Real.log (Kd n) / d - BL) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp hK).atTop_div_const hdR)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have := hL n; rw [abs_le] at this; linarith
  have hmax : Tendsto (fun n => max (L n) 1) atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hLinf
  have hcut : ∀ C : ℝ, Tendsto (cutP C L) atTop (𝓝 0) := fun C => by
    have := hmax.inv_tendsto_atTop.const_mul C
    rw [mul_zero] at this
    exact this.congr fun n => by simp [cutP, div_eq_mul_inv]
  set Cc := 1 + Real.log 2 + BL
  have hCc : 1 ≤ Cc := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); simp only [Cc]; linarith
  set A := A0P P.β0 d + 1 / d
  have hkey : ∀ n, 1 + Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) + |L n| ≤ Cc * (1 + A * Real.log (Kd n)) ∧
      max (L n) 1 ≤ Cc * (1 + A * Real.log (Kd n)) := fun n => by
    have h1 := log_band_le (K := (Kd n : ℝ)) (by exact_mod_cast hK1 n) (by linarith : 0 ≤ A0P P.β0 d)
    have h2 := hLabs n
    have h3 := hlogK n
    have hA : 0 ≤ A := by positivity
    have h4 : Cc + A * Real.log (Kd n) ≤ Cc * (1 + A * Real.log (Kd n)) := by
      have := mul_le_mul_of_nonneg_right hCc (mul_nonneg hA h3); nlinarith
    have e : Real.log (Kd n) / d = 1 / d * Real.log (Kd n) := by ring
    constructor
    · simp only [Cc, A] at h4 ⊢; rw [e] at h2; nlinarith
    · have : max (L n) 1 ≤ 1 + |L n| := max_le (by linarith [le_abs_self (L n)]) (by linarith [abs_nonneg (L n)])
      have h5 : A0P P.β0 d * Real.log (Kd n) ≥ 0 := mul_nonneg (by linarith) h3
      simp only [Cc, A] at h4 ⊢; rw [e] at h2
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
  have hlimA := (hβA A).const_mul Cc
  rw [mul_zero] at hlimA
  refine ⟨fun n => div_nonneg (by linarith) (by positivity), (hcut (2 * C0)).eventually (ge_mem_nhds hbb), hbb,
    ?_, ?_, fun n => ?_, ?_, ?_, ?_, fun T => ?_⟩
  · unfold bbarP; linarith
  · exact (tendsto_rpow_atTop (by linarith)).comp hK
  · -- the band condition
    have hm1 : 1 ≤ max (L n) 1 := le_max_right _ _
    have h1 := log_band_le (K := (Kd n : ℝ)) (by exact_mod_cast hK1 n) (by linarith : 0 ≤ A0P P.β0 d)
    have hlogL : Real.log (Kd n) ≤ d * (max (L n) 1 + BL) := by
      have := hL n; rw [abs_le] at this
      have h' : Real.log (Kd n) / d ≤ max (L n) 1 + BL := by linarith [le_max_left (L n) 1]
      rwa [div_le_iff₀ hdR, mul_comm] at h'
    unfold cutP
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hlog0 : 0 ≤ Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) := Real.log_nonneg (by
      have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0P P.β0 d); linarith)
    have hl2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hA0' : 0 ≤ A0P P.β0 d := by linarith
    have : Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) ≤
        (Real.log 2 + A0P P.β0 d * d * (1 + BL)) * max (L n) 1 := by
      calc Real.log (1 + (Kd n : ℝ) ^ A0P P.β0 d) ≤ Real.log 2 + A0P P.β0 d * Real.log (Kd n) := h1
        _ ≤ Real.log 2 + A0P P.β0 d * (d * (max (L n) 1 + BL)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA0' hdR.le) hBL]
    nlinarith
  · -- the rate
    refine rate_pow hK ?_
    have h8 : (d : ℝ) - (2 * P.β0 - 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)) = -(8 * bbarP P.β0 d) := by
      unfold bbarP; ring
    rw [h8]
    have : A0P P.β0 d * -(8 * bbarP P.β0 d) = -(2 * P.β0 / d) - 8 * bbarP P.β0 d := by
      unfold A0P; field_simp; ring
    rw [this]; linarith
  · refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (Kd n : ℝ) ^ A0P P.β0 d by
        have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0P P.β0 d); linarith)
      have := abs_nonneg (L n); linarith)) (fun n => ?_) hlimA
    rw [abs_of_nonneg (hΔ0 n), mul_comm Cc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hkey n).1.trans (le_of_eq (mul_comm _ _))) (hΔ0 n)
  · refine squeeze_zero_norm (fun n => ?_) hlimA
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ0 n), mul_comm Cc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hΔ0 n)
    have h := (hkey n).1
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 1 + (Kd n : ℝ) ^ A0P P.β0 d by
      have := Real.rpow_nonneg (Nat.cast_nonneg (Kd n)) (A0P P.β0 d); linarith)
    linarith [mul_comm Cc (1 + A * Real.log (Kd n))]
  · -- `T|Δ_β| ≤ C₀/max(Lₙ,1)`
    have hlim : Tendsto (fun n => |T| * (Δβ n * max (L n) 1)) atTop (𝓝 0) := by
      have : Tendsto (fun n => Δβ n * max (L n) 1) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => mul_nonneg (hΔ0 n) (by positivity)) (fun n => ?_) hlimA
        rw [mul_comm Cc, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hkey n).2.trans (le_of_eq (mul_comm _ _))) (hΔ0 n)
      simpa using this.const_mul |T|
    filter_upwards [hlim.eventually (ge_mem_nhds hC0)] with n hn
    unfold cutP
    rw [le_div_iff₀ (by positivity : (0:ℝ) < max (L n) 1), abs_of_nonneg (hΔ0 n)]
    calc T * Δβ n * max (L n) 1 ≤ |T| * (Δβ n * max (L n) 1) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self T)
            (hΔ0 n)) (by positivity)
      _ ≤ C0 := hn

/-- The representation of the near region (`toRepTr` of `p1CovC` with `DrC`, `D2rN`, `MeC`, on `𝒰ₙ(Θ_c, b) × H`). -/
def repQ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (w : Fin q → E → ℝ) (b : ℕ → ℝ) (RΘ CF BH : ℝ) (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r))
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) : Rep q (P2Vec r) d :=
  (P.p1CovC L Kd x Δ).toRepTr Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))
    (P.calU L Δ Θc b) H kl₁ kl₂

/-- The paper's norming `Δₙ = diag(Iₙ)^{-1/2}`. -/
def ΔP (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n)) :
    ℕ → Fin q → ℝ :=
  fun n a => 1 / √(P.Iβ L Kd x hx n a a)

/-- **Near region of `prop:qumle` at paper level**: under the hypotheses of `cor_verify_d_paper_unknown`
(`prop:quorders` with unknown smoothness, separated quasi-uniform designs, `ass:nlbeta`(i)–(ii)), nonempty designs,
`ass:F`(i)–(ii) on `Θ_c × H` with the nuisance bracket (`QuNearF`, `QuNearF2` with `w_j = w_{γ_j}`), a near raw set
`Θ_n ⊇ ball(ϑ₀,ρ)` kept at distance `ρ` inside `Θ_c`, and the paper's choices `Δₙ = diag(Iₙ)^{-1/2}`,
`Aₙ = K^{A₀}`, `𝒰ₙ = 𝒰(Θ_c, 2C₀/Lₙ)`, `Uₙ = 𝒰(Θ_n, C₀/Lₙ)` (any `C₀ > 0`): (P), (F1)–(F5), (E), (N), (B) hold
(with `Γₙ = ΔₙIₙΔₙ` in (F4)). Every rate is derived; nothing about `Δ` is assumed. -/
theorem nlbetaN_near_paper (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    let R := P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H kl₁ kl₂
    HypP (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H H₁ P.η0 ∧
    HF1 R (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H ∧ HF2 R H ∧ HF3 R ∧
    HF4 R (fun n => diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n)) ∧
    HF5 R ∧ HE R (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H ∧
    HN1 R (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H ∧
    HN2 R (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H ∧ HB R H := by
  intro R
  have hd0 : 0 < d := hd
  obtain ⟨hEig, hΔ0, hiii, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  obtain ⟨-, -, Cm, hCm⟩ := P.cor_verify_d_paper_unknown hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ (P.ΔP L Kd x hx) n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨hb0, hbn, hbb, hs, hA, hbA, hrate, hΔβ, hβL, hbΔ⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => (P.ΔP L Kd x hx) n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  obtain ⟨hL2, hL4⟩ := P.nlbetaN_V3 hd0 L Kd x (P.ΔP L Kd x hx) hx hK1 hDb hxD γ (fun b => (hγ b).1) hL hiii hΔ0
    ⟨Cm, fun n hn => (hCm n hn).1⟩
  have hwm : ∀ j, Measurable (fun ω : E => wP (γ j) ω) := fun j => wP_measurable (γ j)
  have hΘc0 : ball P.ϑ0 ρ ⊆ Θc := hmargin _ (hΘn0 (mem_ball_self hρ))
  have hcut2 : ∀ n, cutP C0 L n ≤ cutP (2 * C0) L n := fun n => by
    unfold cutP; gcongr; linarith
  have hball := P.balls_calU L (P.ΔP L Kd x hx) hρ hΘc0 hΔ0 hβL (cutP (2 * C0) L) (fun T => (hbΔ T).mono fun n hn =>
    hn.trans (hcut2 n))
  have hUball := P.balls_calU L (P.ΔP L Kd x hx) hρ hΘn0 hΔ0 hβL (cutP C0 L) hbΔ
  have hbb' : ∀ᶠ n in atTop, cutP C0 L n + |(P.ΔP L Kd x hx) n P.iβ| ≤ cutP (2 * C0) L n := by
    filter_upwards [hbΔ 1] with n hn
    have e : cutP (2 * C0) L n = cutP C0 L n + cutP C0 L n := by unfold cutP; ring
    rw [e]; linarith
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.nlbetaN_near_hyps hd0 L Kd x (P.ΔP L Kd x hx) hN hN2 hwm hcs hx hK1 hsep
    hDb hxD (cutP (2 * C0) L) hb0 hbb.le hbb hs hbn _ hA (Eventually.of_forall hbA) hrate hball hΔ0 hΔβ hEig hL2 hL4
    Wh kl₁ kl₂
  refine ⟨?_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact P.nlbetaN_hypP L (P.ΔP L Kd x hx) hN.conv hρ hmargin _ _ hbb' hΔ0 hβL hball hUball hHc hHcv hN.η0mem hHi hH₁ hH₁c
      hH₁n



/-- **`prop:qumle` at paper level, maximum-likelihood clause** (conditional on (K), the far bound and
`thm:lk-main`): under the hypotheses of `nlbetaN_near_paper`, for an experiment `X` with `η₀` the true nuisance and
`Γₙ = ΔₙIₙΔₙ` (`Δ = diag(Iₙ)^{-1/2}`), every maximiser of the likelihood over `Uₙ × H₁`, `Uₙ ⊇ 𝒰(Θ_n, C₀/Lₙ)`
(the image of `Θ ∩ {|β − β₀| < C₀/Lₙ}`), satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` in centred coordinates. Named
inputs: `thm:lk-main` (`LikThm`), **(K)** on `𝒰(Θ_n, C₀/Lₙ)` (`prop:kl-ID` with truncation and `ass:nlbeta`(iv)),
the **far bound** on `Uₙ \ 𝒰(Θ_n, C₀/Lₙ)` (`thm:far-U` with `ass:nlbeta`(iii)), the Markov bound at `(0,η₁)`. -/
theorem cor_verify_d_qumle_paper [MeasurableSpace (P2Vec r)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) (X : Exper Ω q (P2Vec r)) (hX0 : X.η₀ = P.η0) (O : Opq Ω q (P2Vec r))
    (hΓ : ∀ n, X.Γ n X.η₀ = diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n))
    (hLK : LikThm X (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      kl₁ kl₂) O)
    (hKL : HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H kl₁ kl₂)
      (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)))
    {U : ℕ → Set (Fin q → ℝ)} (hsub : ∀ n, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n
      {ω | ∃ u ∈ U n \ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n, ∃ η ∈ H₁, -M ≤ X.L n u η ω}) atTop (𝓝 0))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb X η₁ n {ω | X.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × P2Vec r} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  obtain ⟨hP, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ
    hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv
    hHi hH₁ hH₁c hH₁n Wh kl₁ kl₂
  have hΓf : (fun n => X.Γ n X.η₀) =
      fun n => diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n) := funext hΓ
  rw [← hΓf] at h4
  rw [← hX0] at hP
  exact mle_near_far hLK ⟨hP, h1, h2, h3, h4, h5, h6, h7, h8, hKL, h9⟩ hsub hfar hη₁ hMarkov hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- **`cor:verify`, all parts, with `prop:qumle`'s near region and maximum-likelihood clause at paper level**:
`cor_verify_all_51i` ∧ `nlbetaN_near_paper` ∧ `cor_verify_d_qumle_paper`. -/
theorem cor_verify_all_51i_paper.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbetaN_near_paper) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper) :=
  ⟨@cor_verify_all_51i, @MLEJets.NlBeta.NlBetaFamily.nlbetaN_near_paper,
    @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper⟩

end MLEJets.Bridge
