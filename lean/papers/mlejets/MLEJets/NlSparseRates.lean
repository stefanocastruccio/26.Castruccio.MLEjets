import MLEJets.NlSparseSignal
import GaussianLean.Tapers.RateTools

/-!
# `lem:nlsparse` in `L²(g)`: the synthesis distance for (a) and (b)

`H = L²(g dω)` is Mathlib's `Lp ℂ 2 (volume.withDensity g)` (`GaussianLean/Tapers/WeightedL2.lean`), with
`q_k = 𝓕χ(· - k)` (`qVec`) and `p_k = 𝓜(χe^{-i⟨k,·⟩})` (`pVec`); `⟪q_k,q_l⟫ = qinner` (`inner_qVec`) and the
synthesis norm is the spectral integral (`synth_le_of_lintegral`, `_neg`), so the realisation hypotheses of
`nlsparse_signal` / `nlsparse_b_eta` are discharged.

* `nlsparse_signal_L2`: the signal part of `far-H2` in `L²(g)`, from an `L²(g)` bound `A|c|²` on
  `∑ c_n(p_n - q_n)/‖q_n‖` at `S` and `-S` (`η = √A`).
* `nlsparse_b_L2`: (b), with `A = K'ε^{2b}` from `lem:quclose`(b) (`lem_quclose_b_tv`).
* `nlsparse_a_L2`: (a), with `A = ε²` the explicit bound of `gd-lem:close`(b) (`close_b_tv`, via
  `lprM_sub_angFT_tvComb`).
* Rates (all with `C` chosen before `g`, uniform over the class `𝒢`: `DensityRatio`, `LogGrad`, evenness and the power
  bounds with fixed constants, via `taper_sparse_gram_unif`): `nlsparse_a_rate` (general `λ, K, K₀`),
  `lem_nlsparse_a` (the paper's `N_n, 𝓛, M_n, K, λ`; the "negative power of `n`" steps by `nlsparse_a_choices`),
  `lem_nlsparse_b`, `lem_nlsparse_b_band` (band `K/2 ≤ |k|`, `R'/K` absorbed by `nl_band_choices`).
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
/-- **`lem:nlsparse`, signal part in `L²(g)`**: `nlsparse_signal` with `H = L²(g)`, `Q = qVec`, `P = pVec`, given the
spectral bound `∫ g|∑_{n∈±S} (c_n/‖q_n‖)(𝓜 - 𝓕)(χe_n)|² ≤ A ∑|c_n|²` (so `η = √A`). -/
theorem nlsparse_signal_L2 {Cf Mf Cg : ℝ} (hCf : 0 < Cf) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {a : ℝ} (ha : Mf ≤ a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cf Mf → LogGrad g Cg → (∀ ω, g (-ω) = g ω) → Integrable g →
      ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ))
      {R K₀ ρ ρ' A : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' →
      (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ) →
      (∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ') →
      (∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ S, tvCoef g χ L c n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
          ENNReal.ofReal (A * ∑ n ∈ S, ‖c n‖ ^ 2)) →
      (∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ -S, tvCoef g χ L c n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
          ENNReal.ofReal (A * ∑ n ∈ -S, ‖c n‖ ^ 2)) →
      let e := taperErr χ Cf Cg a R K₀
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) * Real.sqrt A
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖(Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ) - 1‖ ≤ eC + δ ∧
        ‖(Matrix.of fun n m => ⟪p n, p' m⟫_ℂ : Matrix S S ℂ)‖ ≤ eP + δ ∧
        ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ eC + eP + 2 * δ := by
  obtain ⟨C, hC, hsig⟩ := nlsparse_signal_unif (Cg := Cg) hCf hχ hne ha M hM
  refine ⟨C, hC, fun g hf hg hev hgi {ι} _ t u L S R K₀ ρ ρ' A hR hRK hK₀ hρ hρ' hS hrow hrow' hint hint' => ?_⟩
  have hsq : Real.sqrt (max A 0) = Real.sqrt A := by
    rcases le_total A 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero'.2 h]
    · rw [max_eq_left h]
  have hmax : ∀ T : Finset (Fin d → ℤ), ∀ c : (Fin d → ℤ) → ℂ,
      ENNReal.ofReal (A * ∑ n ∈ T, ‖c n‖ ^ 2) ≤ ENNReal.ofReal (max A 0 * ∑ n ∈ T, ‖c n‖ ^ 2) :=
    fun T c => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 := synth_le_of_lintegral hf.meas hgi hχ t u L S (le_max_right A 0)
    (fun c => (hint c).trans (hmax S c))
  have h2 := synth_le_of_lintegral_neg hf.meas hgi hχ t u L S (le_max_right A 0)
    (fun c => (hint' c).trans (hmax (-S) c))
  rw [hsq] at h1 h2
  exact hsig g hf hg hev (H := Lp ℂ 2 (wμ volume g)) L S (qVec g χ) (pVec g χ t u) (inner_qVec hf.meas (fun ω => (hf.pos ω).le) hgi hχ)
    hR hRK hK₀ hρ hρ' (Real.sqrt_nonneg A) hS hrow hrow' h1 h2

lemma lat_mem_neg_norm {L : ℝ} {S : Finset (Fin d → ℤ)} {B : ℝ} (hS : ∀ n ∈ S, ‖lat L n‖ ≤ B) :
    ∀ n ∈ -S, ‖lat L n‖ ≤ B := by
  intro n hn
  obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hn
  rw [lat_neg, norm_neg]; exact hS y hy

set_option maxHeartbeats 1000000 in
/-- **`lem:nlsparse`(b) in `L²(g)`**: on a quasi-uniform design with `ε = hK`, the signal part of `far-H2` holds with
`η = (K'ε^{2b})^{1/2}` (`lem_quclose_b_tv`), the taper error `e` (`gd-lem:taperc`(1)) and the separated lattice sums
`ρ, ρ'`. -/
theorem nlsparse_b_L2 (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg b cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * b + d ≤ M₁) (hMd : (d : ℝ) < M₁) (ha : Mr ≤ a) (M : ℝ) (hM : 0 ≤ M)
 :
    ∃ C K' : ℝ, 0 ≤ C ∧ 0 ≤ K' ∧
    ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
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
  obtain ⟨K', hK', hq⟩ := MLEJets.QuClose.lem_quclose_b_tv.{u} CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf
    hMs hMd
  refine ⟨C, K', hC, hK', fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε hhε hε S hS R K₀ ρ ρ' hR hRK hK₀ hρ hρ' hSK hrow
    hrow' => ?_⟩
  have hε0 : 0 ≤ ε := by linarith
  have hgi : Integrable g :=
    integrable_of_power_le hf.meas (fun ω => (hf.pos ω).le) hb hgu
  exact (hsig' g hf hg hev hgi t u L S hR hRK hK₀ hρ hρ' hSK hrow hrow'
    (fun c => hq t u K₁ h κ hW hK₁ hχK hh hhε hε S hS c hf hgl hgu)
    (fun c => hq t u K₁ h κ hW hK₁ hχK hh hhε hε (-S) (lat_mem_neg_norm hS) c hf hgl hgu)).2.2

/-- The explicit `ε²` of `gd-lem:close`(b) (`close_b_tv`), as a function of `h, K, λ`. -/
def closeEps2 (d m : ℕ) (CW L c₀ C₀ cf Cf CG N β χ2 h K lam : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * β) / (c₀ * cf) *
    (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * χ2 * L ^ d *
        ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β) *
        ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
      (2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d *
          (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N)) *
        lam ^ (-(2 * β)))

set_option maxHeartbeats 1000000 in
/-- **`lem:nlsparse`(a) in `L²(g)`, synthesis distance from `gd-lem:close`(b)**: the signal part of `far-H2` with
`η² = ε²` the explicit bound `closeEps2` of `close_b_tv` (low-frequency term `(hK)^{2m+2}λ^{2m+2+d}K^{2d}`,
high-frequency term `λ^{-2β}`). -/
theorem nlsparse_a_L2 {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg β cf Cf a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (M : ℝ) (hM : 0 ≤ M) (CW : ℝ) (m : ℕ)
    (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * β ≤ N)
    (hcf : 0 < cf) :
    ∃ C C₀ c₀ CG : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 ≤ CG ∧
    ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {K lam : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → ∀ (S : Finset (Fin d → ℤ)),
      (∀ n ∈ S, ‖lat L n‖ ≤ K) →
      ∀ {R K₀ ρ ρ' : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' →
      (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ) →
      (∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ') →
      let e := taperErr χ Cr Cg a R K₀
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) *
        Real.sqrt (closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam)
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ eC + eP + 2 * δ := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  obtain ⟨C, hC, hsig'⟩ := nlsparse_signal_L2.{u} (Cg := Cg) hCr hχ hne ha M hM
  obtain ⟨C₀, c₀, hC₀, hc₀, hcl⟩ := close_b_tv.{u} hχ hne hCr
  obtain ⟨CG, hCG, hGb⟩ := hχ.cplx.decay N
  refine ⟨C, C₀, c₀, CG, hC, hC₀, hc₀, hCG, fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hχK K lam hK hlam hΩh S hS R K₀ ρ ρ' hR hRK hK₀
    hρ hρ' hSK hrow hrow' => ?_⟩
  have hint : ∀ T : Finset (Fin d → ℤ), (∀ n ∈ T, ‖lat L n‖ ≤ K) → ∀ c : (Fin d → ℤ) → ℂ,
      ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ T, tvCoef g χ L c n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
      ENNReal.ofReal (closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam *
        ∑ n ∈ T, ‖c n‖ ^ 2) := by
    intro T hT c
    have := hcl t u K₁ h CW κ m hW hd a0 hL h1 hsupp hχK hK hlam hΩh hβ hβm hN hGb T hT c hf hcf hgl hgu
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
    rw [lprM_sub_angFT_tvComb hW hχ.smooth.continuous hχ.compact hχK L T]
  have hgi : Integrable g :=
    integrable_of_power_le hf.meas (fun ω => (hf.pos ω).le) hβ hgu
  exact (hsig' g hf hg hev hgi t u L S hR hRK hK₀ hρ hρ' hSK hrow hrow' (hint S hS)
    (hint (-S) (lat_mem_neg_norm hS))).2.2

end GaussianLean.Taper

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.TaperGrid GaussianLean.WeightedL2
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

universe u

lemma two_terms_le {A' c1 c2 lo hi X : ℝ} (hA : 0 ≤ A') (hlo0 : 0 ≤ lo) (hlo : lo ≤ X) (hhi0 : 0 ≤ hi)
    (hhi : hi ≤ X) : A' * (c1 * lo + c2 * hi) ≤ A' * (|c1| + |c2|) * X := by
  have h1 : c1 * lo ≤ |c1| * X :=
    (mul_le_mul_of_nonneg_right (le_abs_self c1) hlo0).trans (mul_le_mul_of_nonneg_left hlo (abs_nonneg _))
  have h2 : c2 * hi ≤ |c2| * X :=
    (mul_le_mul_of_nonneg_right (le_abs_self c2) hhi0).trans (mul_le_mul_of_nonneg_left hhi (abs_nonneg _))
  calc A' * (c1 * lo + c2 * hi) ≤ A' * (|c1| * X + |c2| * X) := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = _ := by ring

/-- The lattice sum `C_l(2πR/L)^{-M} ≤ C_l(2π/L)^{-M} x` when `R ≥ 𝓛 ≥ 1` and `𝓛^{-M} ≤ x`. -/
lemma lat_rate_le {Cl L M Lsc x : ℝ} (hCl : 0 ≤ Cl) (hL : 0 < L) (hM : 0 ≤ M) (hL1 : 1 ≤ Lsc) {R : ℕ}
    (hR : Lsc ≤ R) (hx : Lsc ^ (-M) ≤ x) :
    Cl * (2 * Real.pi * R / L) ^ (-M) ≤ Cl * (2 * Real.pi / L) ^ (-M) * x := by
  have hR0 : (0 : ℝ) < R := by linarith
  rw [show 2 * Real.pi * R / L = (2 * Real.pi / L) * R by ring, Real.mul_rpow (by positivity) hR0.le,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_nonpos (by linarith) hR (by linarith)).trans hx

set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(a), signal part with rate** (`far-H2` with `ε_n = C𝓛^{-κ₂}`): in `L²(g)`, with the auxiliary
`λ = 𝓛^{κ₂/b₋}` of `gd-lem:close` (`2 ≤ λ`, `λKh ≤ 1`, i.e. `Ω ≤ 1/r_n`), the taper radius `R' = 𝓛`, `R ≥ 𝓛`
lattice spacing (`S ⊆ Rℤ^d`, in a half-space), the band `K₀ ≤ |k| ≤ K`, `‖N(Ĉ,P̂) - I‖ ≤ C𝓛^{-κ₂}`, `C`
independent of the design, of `𝓛, K, K₀, R, h` and `S`. The two "negative power of `n`" steps of the paper are the
hypotheses `(hK)^{2m+2}λ^{2m+2+d}K^{2d} ≤ 𝓛^{-2κ₂}` (low-frequency ratio) and `𝓛/K₀ ≤ 𝓛^{-κ₂}` (`R'/K`). -/
theorem nlsparse_a_rate {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg β cf Cf a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * β ≤ N)
    (hcf : 0 < cf) {bm κ₂ M : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ β) (hκ : 0 < κ₂) (hMd : (d : ℝ) < M)
    (hκM : κ₂ ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {Lsc K K₀ : ℝ} (R : ℕ), 1 ≤ Lsc → 1 ≤ K → 2 ≤ Lsc ^ (κ₂ / bm) → Lsc ^ (κ₂ / bm) * K * h ≤ 1 →
      (h * K) ^ (2 * m + 2) * (Lsc ^ (κ₂ / bm)) ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) ≤
        Lsc ^ (-(2 * κ₂)) →
      2 * Lsc ≤ K₀ → Lsc / K₀ ≤ Lsc ^ (-κ₂) → Lsc ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ‖lat L n‖ ≤ K) → (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n ∈ S, ∀ i, (R : ℤ) ∣ n i) → (∀ n ∈ S, ∀ m ∈ S, n + m ≠ 0) →
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ C * Lsc ^ (-κ₂) := by
  have hM0 : 0 ≤ M := by have : (0 : ℝ) ≤ d := by positivity
                         linarith
  obtain ⟨Cs, C₀, c₀, CG, hCs, hC₀, hc₀, hCG, hA⟩ :=
    nlsparse_a_L2.{u} (Cg := Cg) (cf := cf) (Cf := Cf) hχ hne hd a0 hL h1 hsupp hCr ha M hM0 CW m hβ hβm hN hcf
  obtain ⟨Ce, hCe, he⟩ := taperErr_le hχ Cr Cg a hM0
  obtain ⟨Cl, hCl, hlat⟩ := lat_sep_rows (d := d) hMd
  set A' : ℝ := (2 : ℝ) ^ (2 * β) / (c₀ * cf)
  set c1 : ℝ := Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
        ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * β)
  set c2 : ℝ := 2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d *
          (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N)
  have hA'0 : 0 ≤ A' := by positivity
  set B := max (max (2 * Ce) (Cl * (2 * Real.pi / L) ^ (-M))) (Real.sqrt (A' * (|c1| + |c2|)))
  have hB : 0 ≤ B := le_max_of_le_right (Real.sqrt_nonneg _)
  obtain ⟨Kf, hKf, hfar⟩ := far_rate hB hCs
  refine ⟨Kf, hKf, fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hχK Lsc K K₀ R hL1 hK hlam hΩh hlow hK₀ hRK hR S hSK hSK₀ hdiv hhalf => ?_⟩
  intro p p'
  set lam := Lsc ^ (κ₂ / bm)
  set x := Lsc ^ (-κ₂)
  have hLsc0 : 0 < Lsc := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hxM : Lsc ^ (-M) ≤ x := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hRpos : 0 < R := by exact_mod_cast (show (0 : ℝ) < R by linarith)
  obtain ⟨hrow, hrow'⟩ := hlat hL R hRpos S hdiv
  have hK₀0 : 0 < K₀ := by linarith
  have hρ0 : 0 ≤ Cl * (2 * Real.pi * R / L) ^ (-M) := by positivity
  have key := hA g hf hg hev hgl hgu t u K₁ h κ hW hχK hK hlam hΩh S hSK hLsc0.le hK₀ hK₀0 hρ0 hρ0 hSK₀ hrow (hrow' hhalf)
  refine key.trans ((hfar hx0 hx1 ?_ ?_ hρ0 ?_ hρ0 ?_ (Real.sqrt_nonneg _) ?_).trans le_rfl)
  · -- `e ≥ 0`
    have := hf.one_le_Cf
    have := hg.Cg_nonneg
    have := tauR_nonneg (angFT (cplx χ)) a (-1)
    have := tauR_nonneg (angFT (cplx χ)) a Lsc
    have := (tN2_pos hχ hne).le
    simp only [taperErr]
    positivity
  · -- `e ≤ Bx`
    refine (he Lsc K₀ hL1 hK₀0).trans ?_
    calc Ce * (Lsc / K₀ + Lsc ^ (-M)) ≤ Ce * (x + x) := by gcongr
      _ = 2 * Ce * x := by ring
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) hx0
  · exact (lat_rate_le hCl hL hM0 hL1 hR hxM).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hx0)
  · exact (lat_rate_le hCl hL hM0 hL1 hR hxM).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hx0)
  · -- `η = ε ≤ Bx`
    have hh0 := hW.h_nonneg
    have hlam0 : 0 < lam := by linarith
    have hlo0 : 0 ≤ (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) := by positivity
    have hhi : lam ^ (-(2 * β)) ≤ x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLsc0.le, ← Real.rpow_mul hLsc0.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have : 1 ≤ β / bm := (one_le_div hbm).2 hbβ
      have e1 : κ₂ / bm * -(2 * β) = -(2 * κ₂ * (β / bm)) := by ring
      rw [e1]; push_cast; nlinarith
    have hlo : (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) ≤ x ^ 2 := by
      refine hlow.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLsc0.le]; push_cast; ring_nf
    have hE : closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam ≤ A' * (|c1| + |c2|) * x ^ 2 :=
      two_terms_le hA'0 hlo0 hlo (by positivity) hhi
    calc Real.sqrt (closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam)
        ≤ Real.sqrt (A' * (|c1| + |c2|) * x ^ 2) := Real.sqrt_le_sqrt hE
      _ = Real.sqrt (A' * (|c1| + |c2|)) * x := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx0]
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0


set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(b), signal part with rate**: on a quasi-uniform design, with `ε = hK ≤ 1/2`, the taper radius
`R' = 𝓛`, the lattice spacing `R ≥ 𝓛` (`S ⊆ Rℤ^d`, in a half-space) and the band `K₀ ≤ |k| ≤ ε/h`,
`‖N(Ĉ,P̂) - I‖ ≤ C(ε^b + 𝓛/K₀ + 𝓛^{-M})` for every `M > d`, `C` independent of the design and of
`ε, 𝓛, K₀, R, h, S`. With `ε ≤ C𝓛^{-κ₁}` and `𝓛/K₀` a negative power of `n` this is the paper's
`ε_n = C(𝓛^{-κ₁b₋}log𝓛 + τ_𝓛 + 𝓛^{-2M+2d})` (without the logarithm, `lem:quclose`(b) being used for all
linear combinations, and with `τ_𝓛 ≤ C𝓛^{-M}`, `taperErr_le`). -/
theorem lem_nlsparse_b (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg b cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * b + d ≤ M₁) (hMd₁ : (d : ℝ) < M₁) (ha : Mr ≤ a) {M : ℝ} (hMd : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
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
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨Cs, K', hCs, hK', hA⟩ :=
    nlsparse_b_L2.{u} (Cg := Cg) CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf hMs hMd₁ ha M hM0
  obtain ⟨Ce, hCe, he⟩ := taperErr_le hχ Cr Cg a hM0
  obtain ⟨Cl, hCl, hlat⟩ := lat_sep_rows (d := d) hMd
  set B := max (max (3 * Ce) (Cl * (2 * Real.pi / L) ^ (-M) * 3)) (Real.sqrt K' * 3)
  have hB : 0 ≤ B := le_max_of_le_right (by positivity)
  obtain ⟨Kf, hKf, hfar⟩ := far_rate hB hCs
  refine ⟨Kf / 3, by positivity, fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε Lsc K₀ R hhε hε hL1 hK₀ hR S hS hSK₀ hdiv
    hhalf => ?_⟩
  intro p p'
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
  have key := hA g hf hg hev hgl hgu t u K₁ h κ hW hK₁ hχK hh hhε hε S hS (by linarith : (0 : ℝ) ≤ Lsc) hK₀ hK₀0 hρ0 hρ0 hSK₀ hrow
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

set_option maxHeartbeats 1000000 in
/-- **The paper's choices in `lem:nlsparse`(a)** (`𝓛 = x`, `N_n = e^x`, `M_n = x^{κ₁}`, `K = N_n/M_n`, `λ = x^{κ₂/b₋}`,
`n^{-1/d} = e^{-2β₀x/d}`, design `h ≤ C_h n^{-1/d}𝓛^{p}`): if `(m+1)(1/d - 1/(2β₀)) > d/(2β₀)`, then for all large
`x`: `K ≥ 1`, `λ ≥ 2`, `2𝓛 ≤ K/2`, `𝓛/(K/2) ≤ 𝓛^{-κ₂}`, `λKh ≤ 1` (`Ω ≤ 1/r_n`) and the low-frequency ratio
`(hK)^{2m+2}λ^{2m+2+d}K^{2d} ≤ 𝓛^{-2κ₂}` (the two "negative power of `n`" steps). -/
theorem nlsparse_a_choices (m : ℕ) {β₀ κ₁ κ₂ bm Ch ph : ℝ} (hd : 1 ≤ d) (hβ₀ : 0 < β₀) (hbm : 0 < bm)
    (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ x₀, 1 ≤ x₀ ∧ ∀ x, x₀ ≤ x →
      1 ≤ (x ^ κ₁)⁻¹ * Real.exp x ∧ 2 ≤ x ^ (κ₂ / bm) ∧ 2 * x ≤ (x ^ κ₁)⁻¹ * Real.exp x / 2 ∧
      x / ((x ^ κ₁)⁻¹ * Real.exp x / 2) ≤ x ^ (-κ₂) ∧
      ∀ h, 0 ≤ h → h ≤ Ch * Real.exp (-(2 * β₀ / d) * x) * x ^ ph →
        x ^ (κ₂ / bm) * ((x ^ κ₁)⁻¹ * Real.exp x) * h ≤ 1 ∧
        (h * ((x ^ κ₁)⁻¹ * Real.exp x)) ^ (2 * m + 2) * (x ^ (κ₂ / bm)) ^ (2 * (m : ℝ) + 2 + d) *
          ((x ^ κ₁)⁻¹ * Real.exp x) ^ (2 * (d : ℝ)) ≤ x ^ (-(2 * κ₂)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set a := κ₂ / bm with ha_def
  have ha : 0 < a := div_pos hκ hbm
  set γ₁ := 2 * β₀ / d - 1 with hγ₁
  have hgap : 0 < (m + 1) * (1 / d - 1 / (2 * β₀)) - d / (2 * β₀) := by linarith
  have hγ₁eq : γ₁ = 2 * β₀ * (1 / d - 1 / (2 * β₀)) := by simp only [γ₁]; field_simp
  have hγ₁0 : 0 < γ₁ := by
    rw [hγ₁eq]
    have : 0 < (m + 1) * (1 / (d : ℝ) - 1 / (2 * β₀)) := lt_of_le_of_lt (by positivity) hm
    have : 0 < 1 / (d : ℝ) - 1 / (2 * β₀) := pos_of_mul_pos_right this (by positivity)
    positivity
  set γ := (2 * (m : ℝ) + 2) * γ₁ - 2 * d with hγ
  have hγ0 : 0 < γ := by
    have : γ = 4 * β₀ * ((m + 1) * (1 / d - 1 / (2 * β₀)) - d / (2 * β₀)) := by
      simp only [γ, γ₁]; field_simp; ring
    rw [this]; positivity
  have e1 := eventually_log_affine_le hγ₁0 (a - κ₁ + ph) (Real.log Ch)
  have e2 := eventually_log_affine_le hγ0
    ((2 * m + 2) * (ph - κ₁) + a * (2 * m + 2 + d) - 2 * d * κ₁ + 2 * κ₂) ((2 * m + 2) * Real.log Ch)
  have e3 := eventually_log_affine_le one_pos (1 + κ₁ + κ₂) (Real.log 4)
  have e4 := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / a)
  obtain ⟨x₀, hx₀⟩ := (e1.and (e2.and (e3.and (e4.and (Filter.eventually_ge_atTop (1 : ℝ)))))).exists_forall_of_atTop
  refine ⟨max x₀ 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, hx1⟩ := hx₀ x (le_of_max_le_left hx)
  set K := (x ^ κ₁)⁻¹ * Real.exp x
  set lam := x ^ (κ₂ / bm)
  have hx0 : 0 < x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have rp : ∀ p : ℝ, x ^ p = Real.exp (ℓ * p) := fun p => Real.rpow_def_of_pos hx0 p
  have hKe : K = Real.exp (x - κ₁ * ℓ) := by
    simp only [K]; rw [rp, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hlam : lam = Real.exp (ℓ * a) := rp a
  have hlog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- `2x ≤ K/2`, i.e. `4x ≤ K`
  have h4x : 4 * x ≤ K := by
    rw [hKe, show 4 * x = Real.exp (Real.log 4 + ℓ) by
      rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 4 by norm_num), Real.exp_log hx0]]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  refine ⟨by linarith, ?_, by linarith, ?_, fun h hh0 hh => ?_⟩
  · rw [hlam, show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ ha] at h4; linarith
  · rw [rp, hKe, div_div_eq_mul_div, show x * 2 = Real.exp (ℓ + Real.log 2) by
      rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_log hx0], ← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · have hH : h ≤ Real.exp (Real.log Ch + ph * ℓ - 2 * β₀ / d * x) := by
      refine hh.trans (le_of_eq ?_)
      rw [rp, show Real.log Ch + ph * ℓ - 2 * β₀ / d * x = Real.log Ch + (-(2 * β₀ / d) * x + ℓ * ph) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hCh, mul_assoc]
    have hK0 : 0 ≤ K := by rw [hKe]; positivity
    have hhK : h * K ≤ Real.exp (Real.log Ch + (ph - κ₁) * ℓ - γ₁ * x) := by
      calc h * K ≤ Real.exp (Real.log Ch + ph * ℓ - 2 * β₀ / d * x) * K := mul_le_mul_of_nonneg_right hH hK0
        _ = _ := by rw [hKe, ← Real.exp_add]; congr 1; simp only [γ₁]; ring
    constructor
    · calc lam * K * h = lam * (h * K) := by ring
        _ ≤ Real.exp (ℓ * a) * Real.exp (Real.log Ch + (ph - κ₁) * ℓ - γ₁ * x) := by
            rw [hlam]; exact mul_le_mul_of_nonneg_left hhK (by positivity)
        _ ≤ 1 := by
            rw [← Real.exp_add, ← Real.exp_zero]
            refine Real.exp_le_exp.2 ?_
            nlinarith
    · have hp : (h * K) ^ (2 * m + 2) ≤ Real.exp (((2 * m + 2 : ℕ) : ℝ) *
          (Real.log Ch + (ph - κ₁) * ℓ - γ₁ * x)) := by
        rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by positivity) hhK _
      have hl : lam ^ (2 * (m : ℝ) + 2 + d) = Real.exp (ℓ * a * (2 * (m : ℝ) + 2 + d)) := by
        rw [hlam, ← Real.exp_mul]
      have hk : K ^ (2 * (d : ℝ)) = Real.exp ((x - κ₁ * ℓ) * (2 * (d : ℝ))) := by
        rw [hKe, ← Real.exp_mul]
      rw [hl, hk, rp]
      calc (h * K) ^ (2 * m + 2) * Real.exp (ℓ * a * (2 * (m : ℝ) + 2 + d)) *
            Real.exp ((x - κ₁ * ℓ) * (2 * (d : ℝ)))
          ≤ Real.exp (((2 * m + 2 : ℕ) : ℝ) * (Real.log Ch + (ph - κ₁) * ℓ - γ₁ * x)) *
            Real.exp (ℓ * a * (2 * (m : ℝ) + 2 + d)) * Real.exp ((x - κ₁ * ℓ) * (2 * (d : ℝ))) := by
            gcongr
        _ ≤ Real.exp (ℓ * -(2 * κ₂)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            push_cast
            have : γ * x = (2 * (m : ℝ) + 2) * γ₁ * x - 2 * d * x := by simp only [γ]; ring
            nlinarith


/-- `𝓛 = log N_n = log n/(2β₀)` (`N_n = n^{1/(2β₀)}`). -/
def nlLsc (β₀ n : ℝ) : ℝ := Real.log n / (2 * β₀)

/-- `K = N_n/M_n = M_n^{-1}n^{1/(2β₀)}`, `M_n = 𝓛^{κ₁}`. -/
def nlK (β₀ κ₁ n : ℝ) : ℝ := (nlLsc β₀ n ^ κ₁)⁻¹ * n ^ (1 / (2 * β₀))

set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(a), signal part, with the paper's choices**: `N_n = n^{1/(2β₀)}`, `𝓛 = log N_n` (`nlLsc`),
`M_n = 𝓛^{κ₁}`, `K = N_n/M_n` (`nlK`), the band `K/2 ≤ |k| ≤ K`, `λ = 𝓛^{κ₂/b₋}`, `R' = 𝓛`, `R ≥ 𝓛`, a design with
`h ≤ C_h n^{-1/d}𝓛^{p}` and `(m+1)(1/d - 1/(2β₀)) > d/(2β₀)`: for all `n ≥ n₀`,
`‖N(Ĉ,P̂) - I‖ ≤ C𝓛^{-κ₂}`, with `C, n₀` chosen before `g` and uniform over the class (`DensityRatio`, `LogGrad`,
evenness and the power bounds with fixed constants), the design and `S`. The two "negative power of `n`" steps are
proved (`nlsparse_a_choices`); the noise part `ε'_n = CM_n^{-2β₀}` is `nlsparse_noise_rate`. -/
theorem lem_nlsparse_a {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg β cf Cf a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * β ≤ N) (hcf : 0 < cf)
    {bm κ₂ β₀ κ₁ Ch ph : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ β) (hκ : 0 < κ₂) (hβ₀ : 0 < β₀)
    (hCh : 0 < Ch) (hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) :
    ∃ C n₀, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ n : ℝ, n₀ ≤ n → h ≤ Ch * n ^ (-(1 / (d : ℝ))) * nlLsc β₀ n ^ ph →
      ∀ (R : ℕ), nlLsc β₀ n ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ k ∈ S, ‖lat L k‖ ≤ nlK β₀ κ₁ n) → (∀ k ∈ S, nlK β₀ κ₁ n / 2 ≤ ‖lat L k‖) →
      (∀ k ∈ S, ∀ i, (R : ℤ) ∣ k i) → (∀ k ∈ S, ∀ l ∈ S, k + l ≠ 0) →
      let p : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (lat L n)
      let p' : S → Lp ℂ 2 (wμ volume g) := fun n =>
        ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • pVec g χ t u (-lat L n)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ C * nlLsc β₀ n ^ (-κ₂) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, hC, hrate⟩ := nlsparse_a_rate.{u} (Cg := Cg) (cf := cf) (Cf := Cf) hχ hne hd a0 hL h1 hsupp hCr ha CW m
    hβ hβm hN hcf hbm hbβ hκ (M := κ₂ + d + 1) (by linarith) (by linarith)
  obtain ⟨x₀, hx₀1, hch⟩ := nlsparse_a_choices (d := d) m hd hβ₀ hbm hκ hCh hm
  refine ⟨C, Real.exp (2 * β₀ * x₀), hC, fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hχK n hn hh R hR S hS1 hS2
    hdiv hhalf => ?_⟩
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  set x := nlLsc β₀ n with hxdef
  have hx : x₀ ≤ x := by
    have : 2 * β₀ * x₀ ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn
    simp only [x, nlLsc]; rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨hK1, hlam, hK0, hK0r, hrest⟩ := hch x hx
  have hNn : n ^ (1 / (2 * β₀)) = Real.exp x := by
    rw [Real.rpow_def_of_pos hn0]; congr 1; simp only [x, nlLsc]; ring
  have hKeq : nlK β₀ κ₁ n = (x ^ κ₁)⁻¹ * Real.exp x := by simp only [nlK, hNn, x]
  have hh' : h ≤ Ch * Real.exp (-(2 * β₀ / d) * x) * x ^ ph := by
    refine hh.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hn0]; congr 3; simp only [x, nlLsc]; field_simp
  obtain ⟨hΩ, hlow⟩ := hrest h hW.h_nonneg hh'
  rw [hKeq] at hS1 hS2
  exact hrate g hf hg hev hgl hgu t u K₁ h κ hW hχK R (by linarith) hK1 hlam hΩ hlow hK0 hK0r hR S hS1 hS2
    hdiv hhalf


/-- **The band `K/2 ≤ |k| ≤ K`, `K = e^𝓛𝓛^{-κ₁}`** (`= N_n/M_n` in (a), `= n^{1/d}𝓛^{-κ₁}` in (b)): for all large `𝓛`,
`K ≥ 1`, `2𝓛 ≤ K/2` and `𝓛/(K/2) ≤ 𝓛^{-q}` (`R'/K` a negative power of `n`). -/
theorem nl_band_choices (κ₁ q : ℝ) :
    ∃ x₀, 1 ≤ x₀ ∧ ∀ x, x₀ ≤ x →
      1 ≤ (x ^ κ₁)⁻¹ * Real.exp x ∧ 2 * x ≤ (x ^ κ₁)⁻¹ * Real.exp x / 2 ∧
      x / ((x ^ κ₁)⁻¹ * Real.exp x / 2) ≤ x ^ (-q) := by
  obtain ⟨x₀, hx₀⟩ := ((eventually_log_affine_le one_pos (1 + κ₁ + |q|) (Real.log 4)).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
  refine ⟨max x₀ 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨h3, hx1⟩ := hx₀ x (le_of_max_le_left hx)
  have hx0 : 0 < x := by linarith
  set ℓ := Real.log x
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have rp : ∀ p : ℝ, x ^ p = Real.exp (ℓ * p) := fun p => Real.rpow_def_of_pos hx0 p
  have hKe : (x ^ κ₁)⁻¹ * Real.exp x = Real.exp (x - κ₁ * ℓ) := by
    rw [rp, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hlog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hq : q ≤ |q| := le_abs_self q
  have hqℓ : q * ℓ ≤ |q| * ℓ := mul_le_mul_of_nonneg_right hq hℓ0
  have h4x : 4 * x ≤ (x ^ κ₁)⁻¹ * Real.exp x := by
    rw [hKe, show 4 * x = Real.exp (Real.log 4 + ℓ) by
      rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 4 by norm_num), Real.exp_log hx0]]
    refine Real.exp_le_exp.2 ?_
    nlinarith [abs_nonneg q]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hKe, rp, div_div_eq_mul_div, show x * 2 = Real.exp (ℓ + Real.log 2) by
    rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_log hx0], ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  nlinarith [abs_nonneg q]

set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(b) with the band `K/2 ≤ |k|`, `K = e^𝓛𝓛^{-κ₁}`** (`𝓛 = (1/d)log n`, so `K = n^{1/d}𝓛^{-κ₁}`):
for all `𝓛 ≥ 𝓛₀`, `‖N(Ĉ,P̂) - I‖ ≤ C(ε^b + 𝓛^{-M})`, the term `R'/K` of `lem_nlsparse_b` being absorbed
(`nl_band_choices`); `C, 𝓛₀` are chosen before `g` and uniform over the class. -/
theorem lem_nlsparse_b_band (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg b cf Cf M₁ a : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * b + d ≤ M₁) (hMd₁ : (d : ℝ) < M₁) (ha : Mr ≤ a) {M : ℝ} (hMd : (d : ℝ) < M)
    (κ₁ : ℝ) :
    ∃ C x₀, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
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
  obtain ⟨C, hC, hB⟩ := lem_nlsparse_b.{u} (Cg := Cg) CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf hMs hMd₁ ha
    hMd
  obtain ⟨x₀, hx₀1, hband⟩ := nl_band_choices κ₁ M
  refine ⟨2 * C, x₀, by positivity, fun g hf hg hev hgl hgu {ι} _ t u K₁ h κ hW hK₁ hχK hh ε Lsc R hx hhε hε hR S
    hS hSK hdiv hhalf => ?_⟩
  obtain ⟨-, hK0, hK0r⟩ := hband Lsc hx
  refine (hB g hf hg hev hgl hgu t u K₁ h κ hW hK₁ hχK hh R hhε hε (by linarith) hK0 hR S hS hSK hdiv
    hhalf).trans ?_
  have hεb : 0 ≤ ε ^ b := Real.rpow_nonneg (by linarith) b
  have hLM : 0 ≤ Lsc ^ (-M) := Real.rpow_nonneg (by linarith) _
  nlinarith

end GaussianLean.Taper
