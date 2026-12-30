import MLEJets.NlBetaUpper
import MLEJets.Bridge.P2NoisyPbLower

/-!
# `prop:nlbeta`(a), lower bound: `eq:pb-lower` on the noisy model with the smoothness as a coordinate

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*:

> "Use the construction of the proof of Proposition `prop:nlorders` […] with `K' = N_n/M`, `M` fixed […]
> so for the logarithmic envelope system of `v_β s_β^{(K')}`, whose `m ≥ C|v_β|`, `d_k ≤ ε'm(k)` with
> `ε' = Cϵ log Ω → 0`. In direction `v`, `s_v = v'_τ + v_β s_β^{(K')} + Σ_a v_a s_a` with `v'_τ = v_τ + 2v_β log M` […]
> Lemma `lem:tv-sum`(d) with `η = ½`, `R` large and `κ_Uϖ⁻¹ ≥ c` gives `vᵀIₙv ≥ cB(v)`."

The covariance derivative of `NlBetaFamily.noisyCov` in a jet direction `v` (`v_e = 0`) is `Σ[s_v f₀]` with the
centred symbol `s_v = Dℓ₀(uncentreCLM_{Lₙ} v)`, which is unbounded (`s_β ≈ −2log|ω|`). So `noisy_pb_lower_fixed`
(NlPbLower), which uses power envelopes, does not apply. The covariance-level version `P2CovData.noisy_pb_lower_fixed`
does.

* `integrable_Dℓ_mul_f0`: `Dℓ₀(w)f₀ ∈ L¹`, from the logarithmic envelope and the power decay.
* `noisy_dSig_jet`: `Σ'ₐ = Σ[Dℓ₀(uncentreCLM_{Lₙ}eₐ)f₀]` for a jet coordinate.
* **`noisy_Dv`**: on the jet span, `D_v = Σₐvₐ Σ'ₐ = Σ[s_v f₀]`, `s_v = Dℓ₀(uncentreCLM_{Lₙ}v)`.
* `symb_eq_split`: `s_v = (v_τ + 2v_βLₙ) + Σ_b v_b s_b`. Any constant `c` and remainder `g'` with `c + g' = s_v`
  can be used, for example `c = v'_τ` and `g' = v_β s_β^{(K')} + Σ_a v_a s_a`.
* `densityRatio_f0`: `ass:tr-density`(i) at the truth.
* **`nlbeta_pb_lower_fixed`**: `κ{(1−η)(∫_{ρ≤|ω|≤K'}s_v² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv` on the noisy model with
  the smoothness as a coordinate. It takes Construction 2 data at `n` and any envelope system of `s_v − c`, in
  particular the logarithmic one.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `Dℓ₀(w)f₀ ∈ L¹` for every direction `w`. -/
lemma integrable_Dℓ_mul_f0 (w : Fin q → ℝ) : Integrable fun ω : E => P.Dℓ P.ϑ0 P.η0 ω w * P.f0 ω := by
  obtain ⟨ε, hε, K, s', hs', hK⟩ := P.locDom P.ϑ0 P.η0
  have hK0 : 0 ≤ K := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ((((integrable_logPow_mul 1 hs').const_mul K).const_mul K).const_mul (∑ i, |w i|)).mono'
    ((P.measurable_Dℓ _ _ _).mul P.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  obtain ⟨hf, hd⟩ := hK P.ϑ0 (mem_ball_self hε) ω
  have hD := abs_clm_le hd w
  have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < P.f0 ω from Real.exp_pos _), pow_one]
  calc |P.Dℓ P.ϑ0 P.η0 ω w| * P.f0 ω
      ≤ ((∑ i, |w i|) * (K * (1 + Real.log (1 + ‖ω‖)))) * (K * (1 + ‖ω‖) ^ (-s')) :=
        mul_le_mul hD hf (Real.exp_pos _).le (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg hK0 hl0))
    _ = _ := by ring

/-- `DensityRatio f₀ (C₀/c₀) (2β₀)` (`ass:tr-density`(i) at the truth, `ratio0`). -/
lemma densityRatio_f0 : GaussianLean.Taper.DensityRatio P.f0 (P.C0 / P.c0) (2 * P.β0) where
  pos ω := Real.exp_pos _
  meas := P.f0_meas
  Mf_nonneg := (Nat.cast_nonneg d).trans P.dim_lt.le
  ratio ω η := by
    have := P.ratio0 ω (ω - η)
    rwa [sub_sub_cancel] at this

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The centred symbol `s_v = Dℓ₀(uncentreCLM_{Lₙ}v)` of a jet direction. -/
def symb (n : ℕ) (vj : Fin q → ℝ) (ω : E) : ℝ :=
  P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) vj)

lemma symb_meas (n : ℕ) (vj : Fin q → ℝ) : Measurable (P.symb L n vj) := P.measurable_Dℓ _ _ _

/-- `s_v = (v_τ + 2v_βLₙ) + Σ_b v_b s_b`. -/
lemma symb_eq_split (n : ℕ) (vj : Fin q → ℝ) (ω : E) :
    P.symb L n vj ω = (vj P.iτ + 2 * vj P.iβ * L n) +
      ∑ b ∈ Finset.univ.erase P.iτ, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := by
  have hv : vj = ∑ b, vj b • (Pi.single b 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  simp only [symb]
  rw [uncentreCLM_apply, map_add, map_smul, P.score_τ, smul_eq_mul, mul_one]
  have hs : P.Dℓ P.ϑ0 P.η0 ω vj = ∑ b, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ P.iτ), P.score_τ]
  ring

/-- `Σ'ₐ = Σ[Dℓ₀(uncentreCLM_{Lₙ}eₐ)f₀]` for a jet coordinate of the noisy model. -/
lemma noisy_dSig_jet (n : ℕ) (b : Fin q) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n (P.noisyCov L K xd Δ hΔ σ0sq hσ).η0 (Fin.castSucc b) =
      specCov volume (xd n) (fun ω => P.symb L n (Pi.single b 1) ω * P.f0 ω) := by
  have hne : Fin.castSucc b ≠ Fin.last q := Fin.castSucc_ne_last b
  simp only [P2CovData.dSig]
  rw [ite_eq_right (show Fin.castSucc b ≠ (P.noisyCov L K xd Δ hΔ σ0sq hσ).e from hne), zero_smul, add_zero,
    ← specCov_const_mul]
  congr 1
  funext ω
  exact P.noisy_dF_div L K xd Δ hΔ σ0sq hσ n b ω

/-- **The covariance derivative in a jet direction**: `Σₐvₐ Σ'ₐ = Σ[s_v f₀]` when `v_e = 0`,
`s_v = Dℓ₀(uncentreCLM_{Lₙ}v)`. -/
theorem noisy_Dv (n : ℕ) {v : Fin (q + 1) → ℝ} (hv : v (Fin.last q) = 0) :
    ∑ a, v a • (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n (P.noisyCov L K xd Δ hΔ σ0sq hσ).η0 a =
      specCov volume (xd n) (fun ω => P.symb L n (fun b => v (Fin.castSucc b)) ω * P.f0 ω) := by
  rw [Fin.sum_univ_castSucc, hv, zero_smul, add_zero]
  have hv' : (fun b => v (Fin.castSucc b)) = ∑ b, v (Fin.castSucc b) • (Pi.single b 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hfun : (fun ω => P.symb L n (fun b => v (Fin.castSucc b)) ω * P.f0 ω) =
      fun ω => ∑ b ∈ Finset.univ, v (Fin.castSucc b) * (P.symb L n (Pi.single b 1) ω * P.f0 ω) := by
    funext ω
    simp only [symb]
    rw [hv', map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_smul, smul_eq_mul]
    ring
  have hlin := specCov_finsetSum (μ := volume) Finset.univ (xd n) (fun b => v (Fin.castSucc b))
    (fun b ω => P.symb L n (Pi.single b 1) ω * P.f0 ω)
    (fun b _ => P.integrable_Dℓ_mul_f0 (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single b 1)))
  rw [hfun]
  refine Eq.trans ?_ hlin.symm
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [P.noisy_dSig_jet L K xd Δ hΔ σ0sq hσ n b]
  rfl

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
/-- **`prop:nlbeta`(a), lower bound, `eq:pb-lower` with a fixed constant on the noisy model with the smoothness as a
coordinate.** There are `κ > 0`, `C_b, C_c ≥ 0` and `ρ₁` such that, at every `n` and for every jet direction `v`
(`v_e = 0`), the following holds for the centred symbol `s_v = Dℓ₀(uncentreCLM_{Lₙ}v)`. Given Construction 2 data on
a sub-design with `ε_N ≤ C_N`, `ε_U ≤ 1` and `ρ ≥ max(ρ₁, 2R, 2r_L, 1)`, any split `s_v = c + g'` with an envelope
system `(g', m, o)`, and a Rayleigh error `d_k ≤ ε'm(k)`:
`κ{(1−η)(∫_{ρ≤|ω|≤K'}s_v² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv`. -/
theorem nlbeta_pb_lower_fixed (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {Lc : ℝ} (hL : 0 < Lc) (hsupp : Function.support χ ⊆ cube c0 Lc) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : 2 * P.β0 + (d : ℝ) / 2 ≤ aτ) (Cs CN : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (v : Fin (q + 1) → ℝ), v (Fin.last q) = 0 →
      ∀ (k : ℕ) (e : Fin k → Fin (K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (xd n ∘ e) P.f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1) ≤ ρ →
      ∀ (u : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → (Fin k ⊕ Fin M') → ℂ) (εN εU : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT P.f0 χ (lat Lc i.1) (lat Lc l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → εN ≤ CN → 0 ≤ εU → εU ≤ 1 →
      ∀ (c ε' : ℝ) (g' m o dk : E → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / Lc) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / Lc) ρ Kb, dk k ≤ ε' * m k) →
      (∀ ω, c + g' ω = P.symb L n (fun b => v (Fin.castSucc b)) ω) →
      (∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis P.f0 (xd n ∘ e) Wi)
          (fun p => P.symb L n (fun b => v (Fin.castSucc b)) p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          P.symb L n (fun b => v (Fin.castSucc b)) (lcPt d (2 * Real.pi / Lc) i.1)| ≤
        ekC P.f0 χ (P.symb L n (fun b => v (Fin.castSucc b))) (lcPt d (2 * Real.pi / Lc) i.1) +
          dk (lcPt d (2 * Real.pi / Lc) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        2 * (v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v)) := by
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hT⟩ := (P.noisyCov L K xd Δ hΔ σ0sq hσ).noisy_pb_lower_fixed A
    (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ) P.densityRatio_f0 hii hχ hne c0 hL hsupp hB ha Cs CN
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun n v hv => ?_⟩
  exact hT n v _ (P.symb_meas L n _) (P.integrable_Dℓ_mul_f0 _) (P.noisy_Dv L K xd Δ hΔ σ0sq hσ n hv)

end NlBetaFamily

end MLEJets.NlBeta
