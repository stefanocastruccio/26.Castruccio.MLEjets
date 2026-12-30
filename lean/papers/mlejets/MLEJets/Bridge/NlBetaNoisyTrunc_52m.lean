import MLEJets.Bridge.NlBetaNoisyV3_52m

/-!
# `prop:nlbeta`(c), general family: the truncation level of (F1) at the paper's centring `Lₙ = log N_n`

Paper: `supp/part2.tex` l.597–601 (`A = n^{C_A}`, `C_A` large, `κₙ = 4C₀/L`; "`log(f_p/f₀)` is bounded for
`|ω| ≤ A`"). With `N_n = K_n^{1/(2β₀)}`, `Lₙ = log N_n` (`Lsc β₀ K_n`), the truncation level
`Aₙ = K_n^{2/(β₀−d/2)}` satisfies the two conditions of `nlbeta_hypF1_near_52m`:

* **`trunc_natural_52m`**: `Aₙ ≥ 1`, `max(4/Lₙ, 0)·log(1+Aₙ) ≤ 8β₀ + 16β₀/(β₀−d/2)` and `K_nAₙ^{d−(β₀+d/2)} = K_n^{-1} → 0`,
  eventually, when `K_n → ∞`; and `Lₙ → ∞`.

So in `nlbeta_c_eta0_G_52m` / `nlbeta_c_eta0_paper_52m` the truncation level is not an input at the paper's centring.

* **`nlbeta_c_eta0_paper_nat_52m`**: `nlbeta_c_eta0_paper_52m` at `Lₙ = log N_n`, `K_n → ∞`, with the truncation level
  discharged and (V3) in the frequency-domain form of `V3_of_orders_52m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix
open Matrix

variable {d : ℕ}

/-- **The truncation level at `Lₙ = log N_n`** (see the module doc). -/
theorem trunc_natural_52m {β0 : ℝ} (hdβ : (d : ℝ) < 2 * β0) {L : ℕ → ℝ} {K : ℕ → ℕ}
    (hL : ∀ n, L n = Lsc β0 (K n)) (hK : Tendsto K atTop atTop) :
    Tendsto L atTop atTop ∧
    (∀ᶠ n in atTop, 1 ≤ (K n : ℝ) ^ (2 / (β0 - d / 2))) ∧
    (∀ᶠ n in atTop, max (2 * 2 / L n) 0 * Real.log (1 + (K n : ℝ) ^ (2 / (β0 - d / 2))) ≤
      8 * β0 + 16 * β0 / (β0 - d / 2)) ∧
    Tendsto (fun n => (K n : ℝ) * ((K n : ℝ) ^ (2 / (β0 - d / 2))) ^ ((d : ℝ) - (β0 + d / 2))) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β0 := by linarith
  set γ := β0 - d / 2 with hγ
  have hγ0 : 0 < γ := by simp only [γ]; linarith
  have hKr : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hLe : ∀ n, 0 < K n → L n = Real.log (K n : ℝ) / (2 * β0) := fun n hn => by
    rw [hL n, Lsc, noiseFreq, Real.log_rpow (by exact_mod_cast hn)]
    ring
  have hLt : Tendsto L atTop atTop := by
    have h1 : Tendsto (fun n => Real.log (K n : ℝ) / (2 * β0)) atTop atTop :=
      (Real.tendsto_log_atTop.comp hKr).atTop_div_const (by positivity)
    refine h1.congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    exact (hLe n hn).symm
  refine ⟨hLt, ?_, ?_, ?_⟩
  · filter_upwards [hK.eventually_ge_atTop 1] with n hn
    exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  · filter_upwards [hK.eventually_ge_atTop 2] with n hn
    have hK2 : (2 : ℝ) ≤ K n := by exact_mod_cast hn
    have hK0 : (0 : ℝ) < K n := by linarith
    have hlogK : Real.log 2 ≤ Real.log (K n : ℝ) := Real.log_le_log (by norm_num) hK2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlK : 0 < Real.log (K n : ℝ) := lt_of_lt_of_le hlog2 hlogK
    set A := (K n : ℝ) ^ (2 / γ)
    have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by positivity)
    have hlogA : Real.log (1 + A) ≤ Real.log 2 + 2 / γ * Real.log (K n : ℝ) := by
      calc Real.log (1 + A) ≤ Real.log (2 * A) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log A := Real.log_mul (by norm_num) (by linarith)
        _ = Real.log 2 + 2 / γ * Real.log (K n : ℝ) := by rw [Real.log_rpow hK0]
    have hLn : L n = Real.log (K n : ℝ) / (2 * β0) := hLe n (by omega)
    have hLpos : 0 < L n := by rw [hLn]; positivity
    have hmax : max (2 * 2 / L n) 0 = 8 * β0 / Real.log (K n : ℝ) := by
      rw [max_eq_left (by positivity), hLn]; field_simp; ring
    rw [hmax]
    have hl0 : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
    calc 8 * β0 / Real.log (K n : ℝ) * Real.log (1 + A)
        ≤ 8 * β0 / Real.log (K n : ℝ) * (Real.log 2 + 2 / γ * Real.log (K n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = 8 * β0 * (Real.log 2 / Real.log (K n : ℝ)) + 16 * β0 / γ := by field_simp; ring
      _ ≤ 8 * β0 * 1 + 16 * β0 / γ := by
          gcongr
          rw [div_le_one hlK]; exact hlogK
      _ = 8 * β0 + 16 * β0 / γ := by ring
  · have hinv : Tendsto (fun n => ((K n : ℝ))⁻¹) atTop (𝓝 0) := hKr.inv_tendsto_atTop
    refine hinv.congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    have hK0 : (0 : ℝ) < K n := by exact_mod_cast hn
    rw [← Real.rpow_mul hK0.le]
    have e : 2 / γ * ((d : ℝ) - (β0 + d / 2)) = -2 := by
      simp only [γ]; field_simp; ring
    rw [e, Real.rpow_neg hK0.le]
    have : (K n : ℝ) ^ (2 : ℝ) = (K n : ℝ) * (K n : ℝ) := by rw [Real.rpow_two]; ring
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family under `NlBetaAss_52m`, at the paper's centring `Lₙ = log N_n`**:
as `nlbeta_c_eta0_paper_52m`, with the truncation level of (F1) discharged (`trunc_natural_52m`) and (V3) in the
frequency-domain form (`V3_of_orders_52m`): for every `C₀ ≥ 0`, `Δ²∫m²min(C₀,K_nf₀/σ₀²) ≤ C`,
`Δ⁴∫m⁴min(C₀,K_nf₀/σ₀²) → 0` (the orders of `prop:nlbeta`(a), l.604–608). -/
theorem nlbeta_c_eta0_paper_nat_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
    Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    ∀ {Cnz : ℝ}, ((∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)),
    (Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
        (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
          (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0}) →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
     ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_52m D2ℓ L K xd Δ hΔ σ0sq hσ h hS hSκ
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔ0 hβL cE CE hcE hEig Cnz hnoise hω Ds hKid hfar hd3 hfarC hb hdes
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hV3 := P.V3_of_orders_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs hD hxD hwm
    (fun j ω => wP_nonneg _ ω) hω hnoise
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD (hK.eventually_gt_atTop 0) hΔ0 hβL hLt hcE hEig hnoise hV3
    (fun n => (K n : ℝ) ^ (2 / (P.β0 - d / 2))) hA1 hbA hKA Ds hKid hfar hd3 hfarC hb hdes

end NlBetaFamily

end MLEJets.NlBeta
