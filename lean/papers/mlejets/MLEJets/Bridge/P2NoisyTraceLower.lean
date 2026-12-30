import MLEJets.Bridge.P2NoisyPbLower
import MLEJets.Bridge.P2NoisyTVTrace

/-!
# The trace form of `eq:pb-lower` with a fixed constant (complex Construction 2 test vectors)

`P2CovData.noisy_tv_trace` (P2NoisyTVTrace) takes the *realified* model vectors `ũ_{(k,a)}` with a Gram bound `γ̃`;
Construction 2 (`constr2_mixed_concrete`, `constr2_mixed_concrete_pow`) produces *complex* `ũ_k` with Gram matrix
`gramT`. `noisy_pb_lower_fixed` (P2NoisyPbLower) converts one into the other for the Fisher information; here the same
conversion (`rvec ∘ unitTwo`, `hGt_pair_of_gram_op_asymp`, `rvec_pair_close`) feeds `noisy_tv_trace`, giving a
lower bound for `tr(G⁻¹XG⁻¹X)` with a fixed `κ > 0`.

* **`P2CovData.noisy_trace_lower_fixed`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P2CovData

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper
  GaussianLean.L2CosSin GaussianLean.L2Compression MLEJets.Part1Lower

variable {q r d : ℕ} (C : P2CovData q r d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **The trace form of `eq:pb-lower` with a fixed constant on any noisy covariance model** (`noisy_pb_lower_fixed` with
`noisy_tv_trace` in place of `noisy_tv_info`): there are `κ > 0`, `C_b, C_c ≥ 0` and
`ρ₁` such that, at every `n`, for every direction `v` with `D_v = Σ[s_v f₀]`, every sub-design with a whitening, and
all Construction 2 data with `ε_N ≤ C_N`, `ε_U ≤ 1`, `ρ ≥ max(ρ₁, 2R, 2r_L, 1)`, and Rayleigh clause
`|Rayleigh(l2Mat(s_v)) − s_v(k)| ≤ e_k(s_v) + d_k`, `d_k ≤ ε'm(k)`, `s_v = c + g'`, `(g', m, o)` an envelope system:
`κ{(1−η)(∫_{ρ≤|ω|≤K'}(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(G⁻¹XG⁻¹X)` for every symmetric `X` whose sub-design
image satisfies the Rayleigh clause. -/
theorem noisy_trace_lower_fixed {f0 : E → ℝ} (hF0 : ∀ n, C.F n 0 C.η0 = f0) {Cf Mf : ℝ}
    (hf : DensityRatio f0 Cf Mf) (hii : SlowVar f0) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs CN : ℝ) :
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (X : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ), Xᵀ = X →
      ∀ (k : ℕ) (e : Fin k → Fin (C.K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (C.x n ∘ e) f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1) ≤ ρ →
      ∀ (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → (Fin k ⊕ Fin M') → ℂ) (εN εU : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT f0 χ (lat L i.1) (lat L l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (u i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → εN ≤ CN → 0 ≤ εU → εU ≤ 1 →
      ∀ (c ε' : ℝ) (g' m o dk : E → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (u i) ⬝ᵥ ((Wi * X.submatrix e e * Wiᵀ).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (c + g' (lcPt d (2 * Real.pi / L) i.1))| ≤
        ekC f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) i.1) + dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((C.Sig n 0 C.η0)⁻¹ * X * (C.Sig n 0 C.η0)⁻¹ * X).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := C.noisy_tv_trace hF0 hf hχ hne ha Cs L hL
  obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB 1 one_pos
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set CN' := max CN 0
  set κ : ℝ := kappaU (Real.sqrt C.σ0sq * CN') 1 (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹
  have hκ : 0 < κ := mul_pos (kappaU_pos' (by positivity) zero_le_one (by linarith)) (by positivity)
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun n X hX k e he W Wi hWi hWi' hW M' ρ Kb R hR hρn u ut εN εU
    hu1 hgram hclose hnoise hεN0 hNn hεU0 hUn c ε' g' m o dk hgm hmm hom henv hdk hray η hη0 hη1 => ?_⟩
  have h1 := (le_max_left _ _).trans hρn
  have h2 := (le_max_right _ _).trans hρn
  set Ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ :=
    fun p => rvec (unitTwo p.2 • ut p.1) with hUtdef
  have hgramR : ∀ p p', Ut p ⬝ᵥ Ut p' = ((star (unitTwo p.2) * unitTwo p'.2) *
      TaperGrid.gramT f0 χ (lat L p.1.1) (lat L p'.1.1)).re := by
    intro p p'
    simp only [Ut, rvec_dot, star_smul_dot_smul, hgram]
  have hGt := hρ₁ ρ Kb ((le_max_left _ _).trans h1) Ut hgramR
  have hclR : ∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
      (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - Ut p)) ⬝ᵥ
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - Ut p)) ≤
          εU ^ 2 * ∑ p, c p ^ 2 := by
    intro c
    have := rvec_pair_close c (fun i => (Sum.elim (u i) 0 : Fin k ⊕ Fin M' → ℂ)) ut
    simp only [Ut]
    rw [this, ← sum_norm_sq_pair]
    exact hclose _
  have hT' := hT n X hX k e he W Wi hWi hWi' hW M' ρ Kb R hR
    ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) u Ut εN εU
    (γ₀ + 1) hu1 hnoise hεN0 hεU0 (by positivity) hGt hclR c ε' g' m o dk hgm hmm hom henv hdk hray η hη0 hη1
  set Y := (1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
      ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
    η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o with hY
  show κ * Y ≤ _
  rcases le_or_gt 0 Y with hX0 | hX0
  · have hk : κ ≤ kappaU (Real.sqrt C.σ0sq * εN) εU (γ₀ + 1) * ((2 * Real.pi / L) ^ d)⁻¹ := by
      refine mul_le_mul_of_nonneg_right (kappaU_anti (mul_nonneg (Real.sqrt_nonneg _) hεN0) ?_ hεU0 hUn
        (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left (hNn.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hk hX0).trans hT'
  · have hq := trace_inv_mul_inv_self_nonneg _ _ (C.Sig_pd n 0 C.η0) hX
    have : κ * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hX0.le
    linarith

end MLEJets.Bridge.P2CovData
