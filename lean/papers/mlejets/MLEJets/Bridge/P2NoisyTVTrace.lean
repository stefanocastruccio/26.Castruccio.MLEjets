import MLEJets.Bridge.P2NoisyTV
import MLEJets.Bridge.L2Rep

/-!
# `lem:tv-sum`(d) with noise for the perturbation `Σₙ(u) − Σₙ(0)` (field part of `prop:nlkl`, (ID1))

Paper: `supp/part2.tex`, proof of `prop:nlkl` ("(ID1) by (c)", `prop:kl-ID`(c)): the noisy Construction 2 on a
separated sub-design gives `tr(Eₙ(u)²) ≥ κ{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag}`, where `Eₙ(u)` is the whitened
perturbation and the Rayleigh clause is the one of `Σₙ(u) − Σₙ(0)` read on the sub-design.

`P2CovData.noisy_tv_info` states this for the covariance derivative `D_v` and the information. Its proof uses only the
symmetry of `D_v`, so it holds for any symmetric `X`, in particular `X = Σₙ(u) − Σₙ(0)`.

* `L2Rep.trace_E_sq_eq`: if `R` whitens `Σ` by `W` (`WWᵀ = Σₙ(0)`), then
  `tr(Eₙ(u)²) = tr(Σₙ(0)⁻¹XΣₙ(0)⁻¹X)` with `X = Σₙ(u) − Σₙ(0)` (representation-free form of `htr`).
* **`P2CovData.noisy_tv_trace`**: `κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(G⁻¹XG⁻¹X)`,
  `G = Σₙ(0,η₀)`, for every symmetric `X`, with the Rayleigh clause for `W⁻¹X_{T'}W⁻ᵀ`.
* `rayleigh_add_noise`, `rayleigh_noise_shift`: a noise perturbation `tW⁻¹W⁻ᵀ` (the image of `tI` on the sub-design,
  `X_{T'} = Σ_{T'}[g f₀] + tI`) moves each Rayleigh quotient of the Construction 2 test vectors by at most `|t|ε_N²`
  (`lem:tv-noise`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2CosSin GaussianLean.L2Compression

/-- **`tr(Eₙ(u)²)` in covariance form**: if `R` whitens `Σ` by `W`, then `tr(Eₙ(u)²) = tr(G⁻¹XG⁻¹X)`,
`G = Σₙ(0,η₀)`, `X = Σₙ(u,η₀) − G`. -/
theorem L2Rep.trace_E_sq_eq {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {R : L2Rep q N m X}
    {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov Sig W) (n : ℕ) (u : Fin q → ℝ) :
    (R.E n u * R.E n u).trace = ((Sig n 0 R.η₀)⁻¹ * (Sig n u R.η₀ - Sig n 0 R.η₀) * (Sig n 0 R.η₀)⁻¹ *
      (Sig n u R.η₀ - Sig n 0 R.η₀)).trace := by
  obtain ⟨hu, hWW, hrep⟩ := hW n
  set Wi := (W n)⁻¹
  set G := Sig n 0 R.η₀
  set Xm := Sig n u R.η₀ - G
  have hWiW : Wi * W n = 1 := Matrix.nonsing_inv_mul _ hu
  have hWWi : W n * Wi = 1 := Matrix.mul_nonsing_inv _ hu
  have hG1 : Wi * G * Wiᵀ = 1 := by
    rw [← hWW, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, hWiW, Matrix.transpose_one,
      Matrix.mul_one, hWiW]
  have hE : R.E n u = Wi * Xm * Wiᵀ := by
    have h := hrep u R.η₀
    have : R.E n u = Wi * Sig n u R.η₀ * Wiᵀ - 1 := by rw [h]; simp [L2Rep.E]
    rw [this, ← hG1]
    simp only [Xm, Matrix.mul_sub, Matrix.sub_mul]
  have hGi : G⁻¹ = Wiᵀ * Wi := by
    rw [← hWW, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hE, hGi]
  have e1 : Wi * Xm * Wiᵀ * (Wi * Xm * Wiᵀ) = (Wi * Xm * Wiᵀ * Wi * Xm) * Wiᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]


/-- **The noise term in a whitened Rayleigh quotient**: `Re⟨v,(A + tW⁻¹W⁻ᵀ)v⟩ = Re⟨v,Av⟩ + t‖W⁻ᵀv‖²`. -/
lemma rayleigh_add_noise {k : ℕ} (A Wi : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (v : Fin k → ℂ) :
    (star v ⬝ᵥ ((A + t • (Wi * Wiᵀ)).map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re =
      (star v ⬝ᵥ (A.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re +
        t * (star (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v) ⬝ᵥ (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re := by
  have hmap : (A + t • (Wi * Wiᵀ)).map (fun x : ℝ => (x : ℂ)) =
      A.map (fun x : ℝ => (x : ℂ)) + (t : ℂ) • (Wi.map (fun x : ℝ => (x : ℂ)) * Wiᵀ.map (fun x : ℝ => (x : ℂ))) := by
    ext i j
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hst : star (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v) = star v ᵥ* Wi.map (fun x : ℝ => (x : ℂ)) := by
    rw [Matrix.star_mulVec]
    congr 1
  rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, dotProduct_smul, hst,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v) (Wi.map (fun x : ℝ => (x : ℂ))), smul_eq_mul,
    Complex.re_ofReal_mul]

/-- **`lem:tv-noise` moves each Rayleigh quotient by at most `|t|ε_N²`**: under the noise bound of Construction 2,
`|Re⟨uᵢ,(A + tW⁻¹W⁻ᵀ)uᵢ⟩ − Re⟨uᵢ,Auᵢ⟩| ≤ |t|ε_N²`. -/
lemma rayleigh_noise_shift {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (A Wi : Matrix (Fin k) (Fin k) ℝ)
    (t εN : ℝ) (u : ι → Fin k → ℂ)
    (hnoise : ∀ c : ι → ℂ, (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)) ⬝ᵥ
      (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) (i : ι) :
    |(star (u i) ⬝ᵥ ((A + t • (Wi * Wiᵀ)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
      (star (u i) ⬝ᵥ (A.map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re| ≤ |t| * εN ^ 2 := by
  rw [rayleigh_add_noise, add_sub_cancel_left, abs_mul]
  set w := Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u i
  have h := hnoise (Pi.single i 1)
  have hs : ∑ l, (Pi.single i (1 : ℂ) : ι → ℂ) l • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ u l) = w := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp [w]
  have hn : ∑ l, ‖(Pi.single i (1 : ℂ) : ι → ℂ) l‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp
  rw [hs, hn, mul_one] at h
  have h0 : 0 ≤ (star w ⬝ᵥ w).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
    positivity
  rw [abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg t)

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d)

local notation "E" => EuclideanSpace ℝ (Fin d)

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **`lem:tv-sum`(d) with noise for any symmetric perturbation** (the proof of `noisy_tv_info` without the identity
`D_v = Σ[s_vf₀]`): for a symmetric `X`, the Construction 2 data on the sub-design `T'` (whitening `WWᵀ = Σ_{f₀}(T')`)
and the Rayleigh clause for `W⁻¹X_{T'}W⁻ᵀ`,
`κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(G⁻¹XG⁻¹X)`, `G = Σₙ(0,η₀)`. -/
theorem noisy_tv_trace {f0 : E → ℝ} (hF0 : ∀ n, C.F n 0 C.η0 = f0) {Cf Mf : ℝ}
    (hf : DensityRatio f0 Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (X : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ), Xᵀ = X →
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
      (∀ i, |(star (u i) ⬝ᵥ ((Wi * X.submatrix e e * Wiᵀ).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
          (c + g' (lcPt d (2 * Real.pi / L) i.1))| ≤
        ekC f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) i.1) + dk (lcPt d (2 * Real.pi / L) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU (Real.sqrt C.σ0sq * εN) εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((C.Sig n 0 C.η0)⁻¹ * X * (C.Sig n 0 C.η0)⁻¹ * X).trace := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := noisy_tv_sum_d hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun n X hX k e he W Wi hWi hWi' hW M' ρ Kb R hR hRρ hrρ hρ1 u ut εN εU γt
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
  set M := Wi * X.submatrix e e * Wiᵀ
  have hMt : Mᵀ = M := by
    simp only [M, transpose_mul, transpose_transpose, transpose_submatrix, Matrix.mul_assoc]
    rw [hX]
  have h1 := hT k M' ρ Kb R hR hRρ hrρ hρ1 W Wi hWi σ hpd M hMt u ut εN εU γt hu1 hnoise hεN hεU hγt hGt hUt
    c ε' g' m o dk hgm hmm hom henv hdk hσr η hη0 hη1
  rw [abs_of_nonneg (Real.sqrt_nonneg _), hσ2] at h1
  have h2 := noisy_sub_trace_le G X (C.Sig_pd n 0 C.η0) hX e he W Wi hWi' C.σ0sq hsub
  linarith

end P2CovData

end MLEJets.Bridge
