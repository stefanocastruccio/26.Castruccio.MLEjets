import MLEJets.NlSparseRates
import MLEJets.QuCloseTV

/-!
# `lem:nlsparse`(b) uniformly over a compact smoothness range

`lem_nlsparse_b`, `nlsparse_b_L2`, `lem_nlsparse_b_band` (`MLEJets/NlSparseRates.lean`) fix the exponent `b` of the
two-sided power bound of the class; the constants depend on `b` through `lem:quclose`(b). The paper's class `𝒢`
(`supp/tool_far.tex`, before `lem:nlsparse`) has "some smoothness in `[b₋, β₊ + 1]` and fixed constants": in (FR2)
of `cor:far`(b) the upper brackets `f_{p_Q}e^{C₄ρX}` have smoothness `β_Q − C₄ρ/2`, `β_Q` ranging over the far set.
Here the three statements are given with `C` chosen before `b ∈ [b₋, b₊]`, via `lem_quclose_b_tv_unif`.

* `nlsparse_b_L2_unif`, `lem_nlsparse_b_unif`, **`lem_nlsparse_b_band_unif`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.TaperGrid GaussianLean.WeightedL2
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

universe u

set_option maxHeartbeats 1000000 in
/-- **`lem:nlsparse`(b) in `L²(g)`**: on a quasi-uniform design with `ε = hK`, the signal part of `far-H2` holds with
`η = (K'ε^{2b})^{1/2}` (`lem_quclose_b_tv`), the taper error `e` (`gd-lem:taperc`(1)) and the separated lattice sums
`ρ, ρ'`. -/
theorem nlsparse_b_L2_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg bm bp cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * bp + d ≤ M₁) (hMd : (d : ℝ) < M₁) (ha : Mr ≤ a) (M : ℝ) (hM : 0 ≤ M)
 :
    ∃ C K' : ℝ, 0 ≤ C ∧ 0 ≤ K' ∧
    ∀ b : ℝ, bm ≤ b → b ≤ bp → ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 → ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) →
      ∀ {R K₀ ρ ρ' : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' →
      (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ) →
      (∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ') →
      let e := taperErr χ Cr Cg a R K₀
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) * Real.sqrt (K' * ε ^ (2 * b))
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ eC + eP + 2 * δ := by
  obtain ⟨C, hC, hsig'⟩ := nlsparse_signal_L2.{u} (Cg := Cg) hCr hχ hne ha M hM
  obtain ⟨K', hK', hq⟩ := MLEJets.QuClose.lem_quclose_b_tv_unif.{u} CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf
    hMs hMd
  refine ⟨C, K', hC, hK', fun b hb1 hb2 g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε hhε hε S hS R K₀ ρ ρ' hR hRK hK₀ hρ hρ' hSK hrow
    hrow' => ?_⟩
  have hε0 : 0 ≤ ε := by linarith
  have hgi : Integrable g :=
    integrable_of_power_le hf.meas (fun ω => (hf.pos ω).le) (by linarith) hgu
  exact (hsig' g hf hg hev hgi t u L S hR hRK hK₀ hρ hρ' hSK hrow hrow'
    (fun c => hq b hb1 hb2 t u K₁ h κ hW hK₁ hχK hh hhε hε S hS c hf hgl hgu)
    (fun c => hq b hb1 hb2 t u K₁ h κ hW hK₁ hχK hh hhε hε (-S) (lat_mem_neg_norm hS) c hf hgl hgu)).2.2


set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(b), signal part with rate**: on a quasi-uniform design, with `ε = hK ≤ 1/2`, the taper radius
`R' = 𝓛`, the lattice spacing `R ≥ 𝓛` (`S ⊆ Rℤ^d`, in a half-space) and the band `K₀ ≤ |k| ≤ ε/h`,
`‖N(Ĉ,P̂) - I‖ ≤ C(ε^b + 𝓛/K₀ + 𝓛^{-M})` for every `M > d`, `C` independent of the design and of
`ε, 𝓛, K₀, R, h, S`. With `ε ≤ C𝓛^{-κ₁}` and `𝓛/K₀` a negative power of `n` this is the paper's
`ε_n = C(𝓛^{-κ₁b₋}log𝓛 + τ_𝓛 + 𝓛^{-2M+2d})` (without the logarithm, `lem:quclose`(b) being used for all
linear combinations, and with `τ_𝓛 ≤ C𝓛^{-M}`, `taperErr_le`). -/
theorem lem_nlsparse_b_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg bm bp cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * bp + d ≤ M₁) (hMd₁ : (d : ℝ) < M₁) (ha : Mr ≤ a) {M : ℝ} (hMd : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp → ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε Lsc K₀ : ℝ} (R : ℕ), h ≤ ε → ε ≤ 1 / 2 → 1 ≤ Lsc → 2 * Lsc ≤ K₀ → Lsc ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) → (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n ∈ S, ∀ i, (R : ℤ) ∣ n i) → (∀ n ∈ S, ∀ m ∈ S, n + m ≠ 0) →
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ C * (ε ^ b + Lsc / K₀ + Lsc ^ (-M)) := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨Cs, K', hCs, hK', hA⟩ :=
    nlsparse_b_L2_unif.{u} (Cg := Cg) CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf hMs hMd₁ ha M hM0
  obtain ⟨Ce, hCe, he⟩ := taperErr_le hχ Cr Cg a hM0
  obtain ⟨Cl, hCl, hlat⟩ := lat_sep_rows (d := d) hMd
  set B := max (max (3 * Ce) (Cl * (2 * Real.pi / L) ^ (-M) * 3)) (Real.sqrt K' * 3)
  have hB : 0 ≤ B := le_max_of_le_right (by positivity)
  obtain ⟨Kf, hKf, hfar⟩ := far_rate hB hCs
  refine ⟨Kf / 3, by positivity, fun b hb1 hb2 g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε Lsc K₀ R hhε hε hL1 hK₀ hR S hS hSK₀ hdiv
    hhalf => ?_⟩
  intro p p'
  have hb0 : 0 ≤ b := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hK₀0 : 0 < K₀ := by linarith
  set x := (ε ^ b + Lsc / K₀ + Lsc ^ (-M)) / 3
  have h1x : ε ^ b ≤ 1 := Real.rpow_le_one hε0 (by linarith) hb0
  have h2x : Lsc / K₀ ≤ 1 := by rw [div_le_one hK₀0]; linarith
  have h3x : Lsc ^ (-M) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hεb : 0 ≤ ε ^ b := by positivity
  have hq : 0 ≤ Lsc / K₀ := by positivity
  have hp : 0 ≤ Lsc ^ (-M) := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by simp only [x]; linarith
  have hRpos : 0 < R := by exact_mod_cast (show (0 : ℝ) < R by linarith)
  obtain ⟨hrow, hrow'⟩ := hlat hL R hRpos S hdiv
  have hρ0 : 0 ≤ Cl * (2 * Real.pi * R / L) ^ (-M) := by positivity
  have key := hA b hb1 hb2 g hf hg hev hgl hgu t u K₁ h κ hW hK₁ hχK hh hhε hε S hS (by linarith : (0 : ℝ) ≤ Lsc) hK₀ hK₀0 hρ0 hρ0 hSK₀ hrow
    (hrow' hhalf)
  have hlatB : Cl * (2 * Real.pi * R / L) ^ (-M) ≤ B * x := by
    refine (lat_rate_le hCl hL hM0 hL1 hR (x := 3 * x) (by simp only [x]; linarith)).trans ?_
    calc Cl * (2 * Real.pi / L) ^ (-M) * (3 * x) = Cl * (2 * Real.pi / L) ^ (-M) * 3 * x := by ring
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hx0
  refine key.trans ((hfar hx0 hx1 ?_ ?_ hρ0 hlatB hρ0 hlatB (Real.sqrt_nonneg _) ?_).trans (le_of_eq ?_))
  · have := hf.one_le_Cf
    have := hg.Cg_nonneg
    have := tauR_nonneg (angFT (cplx χ)) a (-1)
    have := tauR_nonneg (angFT (cplx χ)) a Lsc
    have := (tN2_pos hχ hne).le
    simp only [taperErr]
    positivity
  · refine (he Lsc K₀ hL1 hK₀0).trans ?_
    calc Ce * (Lsc / K₀ + Lsc ^ (-M)) ≤ Ce * (3 * x) := by
          gcongr; simp only [x]; linarith
      _ = 3 * Ce * x := by ring
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) hx0
  · rw [Real.sqrt_mul hK', show ε ^ (2 * b) = (ε ^ b) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]; ring_nf, Real.sqrt_sq hεb]
    calc Real.sqrt K' * ε ^ b ≤ Real.sqrt K' * 3 * x := by
          rw [mul_assoc]; gcongr; simp only [x]; linarith
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0
  · simp only [x]; ring


set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(b) with the band `K/2 ≤ |k|`, `K = e^𝓛𝓛^{-κ₁}`** (`𝓛 = (1/d)log n`, so `K = n^{1/d}𝓛^{-κ₁}`):
for all `𝓛 ≥ 𝓛₀`, `‖N(Ĉ,P̂) - I‖ ≤ C(ε^b + 𝓛^{-M})`, the term `R'/K` of `lem_nlsparse_b` being absorbed
(`nl_band_choices`); `C, 𝓛₀` are chosen before `g` and uniform over the class. -/
theorem lem_nlsparse_b_band_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg bm bp cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * bp + d ≤ M₁) (hMd₁ : (d : ℝ) < M₁) (ha : Mr ≤ a) {M : ℝ} (hMd : (d : ℝ) < M)
    (κ₁ : ℝ) :
    ∃ C x₀, 0 ≤ C ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp → ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
      ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε Lsc : ℝ} (R : ℕ), x₀ ≤ Lsc → h ≤ ε → ε ≤ 1 / 2 → Lsc ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) →
      (∀ n ∈ S, (Lsc ^ κ₁)⁻¹ * Real.exp Lsc / 2 ≤ ‖lat L n‖) →
      (∀ n ∈ S, ∀ i, (R : ℤ) ∣ n i) → (∀ n ∈ S, ∀ m ∈ S, n + m ≠ 0) →
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ C * (ε ^ b + Lsc ^ (-M)) := by
  obtain ⟨C, hC, hB⟩ := lem_nlsparse_b_unif.{u} (Cg := Cg) CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf hMs hMd₁ ha
    hMd
  obtain ⟨x₀, hx₀1, hband⟩ := nl_band_choices κ₁ M
  refine ⟨2 * C, x₀, by positivity, fun b hb1 hb2 g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε Lsc R hx hhε hε hR S
    hS hSK hdiv hhalf => ?_⟩
  obtain ⟨-, hK0, hK0r⟩ := hband Lsc hx
  refine (hB b hb1 hb2 g hf hg hev hgl hgu t u K₁ h κ hW hK₁ hχK hh R hhε hε (by linarith) hK0 hR S hS hSK hdiv
    hhalf).trans ?_
  have hεb : 0 ≤ ε ^ b := Real.rpow_nonneg (by linarith) b
  have hLM : 0 ≤ Lsc ^ (-M) := Real.rpow_nonneg (by linarith) _
  nlinarith


end GaussianLean.Taper
