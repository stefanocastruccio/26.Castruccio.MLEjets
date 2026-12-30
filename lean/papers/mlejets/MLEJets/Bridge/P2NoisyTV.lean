import MLEJets.NlTestVec

/-!
# `lem:tv-sum`(d) with noise components on an arbitrary noisy covariance model

Paper: `supp/part2.tex`, proofs of `prop:nlorders` and `prop:nlbeta`(a), *Lower bound*: the noisy
Construction 2 on a separated sub-design `T'` gives `vᵀIₙv ≥ ½tr(Σ'⁻¹(WMWᵀ)Σ'⁻¹(WMWᵀ))` with
`M = l2Mat(csBasis f₀ T' W⁻¹)(s_v)`.

`noisy_tv_rawInfo` (NlTestVec) states this on `P1ScoreFamily.rawInfo`, whose score symbols are bounded. Its proof
uses only covariance-level data: the truth `f₀`, the noise variance, and the identity `D_v = Σ[s_v f₀]` for the
covariance derivative in direction `v`. This file states it at that level, for every `P2CovData`. The symbol `s_v`
can then be unbounded, for example the logarithmic smoothness score of `prop:nlbeta`.

* `P2CovData.Info_eq_of`: the information of the model is `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`.
* `P2CovData.quad_Info_eq`: `vᵀIₙv = ½tr(Σ⁻¹D_vΣ⁻¹D_v)`, `D_v = Σₐvₐ Σ'ₐ`.
* **`P2CovData.noisy_tv_info`**: `κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv` for any
  direction whose covariance derivative is `Σ[s_v f₀]`. It takes the Construction 2 data (`u`, `ũ`, the noise
  bound, closeness, and the Rayleigh clause for `l2Mat(csBasis f₀ T' W⁻¹)(s_v)`) and an envelope system
  `(g', m, o)` of `s_v − c`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P2CovData

open MeasureTheory Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2CosSin GaussianLean.L2Compression

variable {q r d : ℕ} (C : P2CovData q r d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The information of the concrete noisy model is `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`. -/
lemma Info_eq_of (A : P2Atoms q r C.K) (n : ℕ) :
    (C.toModel A).Info n 0 (C.toModel A).η0 = Matrix.of fun a b =>
      ((C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a * (C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 b).trace / 2 := by
  ext a b
  have hI := congrFun (congrFun ((C.isCovModel A).toP2IsCovAt.Info_eq n) a) b
  rw [hI, Matrix.of_apply, Matrix.of_apply]
  rfl

/-- `vᵀIₙv = ½tr(Σ⁻¹D_vΣ⁻¹D_v)` with `D_v = Σₐvₐ Σ'ₐ`. -/
lemma quad_Info_eq (A : P2Atoms q r C.K) (n : ℕ) (v : Fin q → ℝ) :
    v ⬝ᵥ ((C.toModel A).Info n 0 (C.toModel A).η0 *ᵥ v) =
      ((C.Sig n 0 C.η0)⁻¹ * (∑ a, v a • C.dSig n C.η0 a) * (C.Sig n 0 C.η0)⁻¹ *
        (∑ a, v a • C.dSig n C.η0 a)).trace / 2 := by
  rw [C.Info_eq_of A n]
  exact quad_info_eq _ _ v

lemma dSigv_symm (n : ℕ) (v : Fin q → ℝ) : (∑ a, v a • C.dSig n C.η0 a)ᵀ = ∑ a, v a • C.dSig n C.η0 a := by
  simp only [transpose_sum, transpose_smul, dSig_symm]

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **`eq:pb-lower` at one `n` on any noisy covariance model** (`lem:tv-sum`(d) for the noisy Construction 2 on the
sub-design `T'`, then `noisy_sub_trace_le`): if the covariance derivative in direction `v` is `D_v = Σ[s_v f₀]`, then
for the compression `M = l2Mat(csBasis f₀ T' W⁻¹)(s_v)` (whitening `WWᵀ = Σ_{f₀}(T')`),
`κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ 2vᵀIₙv`. -/
theorem noisy_tv_info (A : P2Atoms q r C.K) {f0 : E → ℝ} (hF0 : ∀ n, C.F n 0 C.η0 = f0) {Cf Mf : ℝ}
    (hf : DensityRatio f0 Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (v : Fin q → ℝ) (sv : E → ℝ), Measurable sv →
      Integrable (fun ω => sv ω * f0 ω) →
      ∑ a, v a • C.dSig n C.η0 a = specCov volume (C.x n) (fun ω => sv ω * f0 ω) →
      ∀ (k : ℕ) (e : Fin k → Fin (C.K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (C.x n ∘ e) f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ)
        (εN εU γt : ℝ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤ γt * ∑ p, c p ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ⬝ᵥ
          (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (u p.1) (0 : Fin M' → ℂ))) - ut p)) ≤
            εU ^ 2 * ∑ p, c p ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : E → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis f0 (C.x n ∘ e) Wi) (fun p => sv p.1)).map
          (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re - (c + g' (lcPt d (2 * Real.pi / L) i.1))| ≤
        ekC f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) i.1) + dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU (Real.sqrt C.σ0sq * εN) εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        2 * (v ⬝ᵥ ((C.toModel A).Info n 0 (C.toModel A).η0 *ᵥ v)) := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := noisy_tv_sum_d hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun n v sv hsm hsi hDv k e he W Wi hWi hWi' hW M' ρ Kb R hR hRρ hrρ hρ1 u ut εN εU γt
    hu1 hnoise hεN hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσr η hη0 hη1 => ?_⟩
  have hσ := C.σ0sq_pos
  set σ := Real.sqrt C.σ0sq
  have hσ2 : σ ^ 2 = C.σ0sq := Real.sq_sqrt hσ.le
  set G := C.Sig n 0 C.η0
  have hG : G = specCov volume (C.x n) f0 + C.σ0sq • 1 := by
    simp only [G]; rw [Sig_zero, Sf, hF0]
  have hsub : W * Wᵀ + C.σ0sq • 1 = G.submatrix e e := by
    rw [hW, hG, specCov_comp]
    ext i j
    simp [Matrix.one_apply, he.eq_iff]
  have hpd : (W * Wᵀ + σ ^ 2 • 1).PosDef := by
    rw [hσ2, hsub]; exact (C.Sig_pd n 0 C.η0).submatrix he
  set Dv := ∑ a, v a • C.dSig n C.η0 a
  have hM : l2Mat (csMeas volume) (csBasis f0 (C.x n ∘ e) Wi) (fun p => sv p.1) = Wi * Dv.submatrix e e * Wiᵀ := by
    have hpos : ∀ ω, 0 ≤ f0 ω := fun ω => by rw [← hF0 n]; exact C.F_nonneg n 0 C.η0 ω
    rw [l2Mat_csBasis hpos hf.meas hsm.aestronglyMeasurable hsi, specCov_comp, hDv]
  rw [hM] at hσr
  set M := Wi * Dv.submatrix e e * Wiᵀ
  have hMt : Mᵀ = M := by
    simp only [M, transpose_mul, transpose_transpose, transpose_submatrix, Matrix.mul_assoc]
    rw [show Dvᵀ = Dv from C.dSigv_symm n v]
  have h1 := hT k M' ρ Kb R hR hRρ hrρ hρ1 W Wi hWi σ hpd M hMt u ut εN εU γt hu1 hnoise hεN hεU hγt hGt hUt
    c ε' g' m o dk hgm hmm hom henv hdk hσr η hη0 hη1
  rw [abs_of_nonneg (Real.sqrt_nonneg _), hσ2] at h1
  have h2 := noisy_sub_trace_le G Dv (C.Sig_pd n 0 C.η0) (C.dSigv_symm n v) e he W Wi hWi' C.σ0sq hsub
  rw [C.quad_Info_eq A n v]
  linarith

end MLEJets.Bridge.P2CovData
