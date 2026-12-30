import MLEJets.NlSparseRates

/-!
# `lem:nlsparse`(a) uniform over a compact `β` range, with a local lower bound

For FR2 (iii) (the signal bound at the upper bracket `f⁺_p`), the density class must allow
* `β` to range over a compact interval `[b₁, b₂]` with `d < 2b₁`, `2b₂ < 2m + 2 + d` (constants uniform in `β`);
* the lower power bound to hold only on the ball `|ω| ≤ K` of the band (the upper bracket has lower exponent
  `2ν` and upper exponent `2ν − C₄ρ`; on `|ω| ≤ K` the two differ by the factor `(1+K)^{C₄ρ}`, bounded when
  `ρ log K` is).

* `ballRpowConst_anti`, `dyadicSum_anti`: the `β`-dependent constants of `closeEps2` are monotone.
* `sum_tvCoef_sq_le_loc`, `close_b_tv_loc`: `close_b_tv` with the lower bound only on `|ω| ≤ K`, constants
  independent of `β, c_f, C_f`.
* `nlsparse_a_L2_loc`: `nlsparse_a_L2` likewise.
* **`nlsparse_a_rate_unif`**: `nlsparse_a_rate` with `C` uniform over `β ∈ [b₁, b₂]` and the local lower bound.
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

/-- `ballRpowConst` is antitone in the exponent on `(-d, ∞)`. -/
theorem ballRpowConst_anti (hd : 1 ≤ d) {e e' : ℝ} (he : -(d : ℝ) < e) (hee : e ≤ e') :
    ballRpowConst E e' ≤ ballRpowConst E e := by
  have hd' : 1 ≤ Module.finrank ℝ E := by simpa using hd
  have hfin := setLIntegral_norm_rpow_ball_one_lt_top (V := E) hd' (e := e) (by simpa using he)
  unfold ballRpowConst
  refine ENNReal.toReal_mono hfin.ne ?_
  refine setLIntegral_mono_ae' (measurableSet_lt (by fun_prop) measurable_const) ?_
  have : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by
    intro h; have := congrArg (fun v : E => v ⟨0, hd⟩) h; simp at this⟩⟩
  have h0 : ∀ᵐ ω : E ∂volume, ω ≠ 0 := by
    refine ae_iff.2 ?_
    have e : {a : E | ¬a ≠ 0} = {0} := by ext; simp
    rw [e]; exact measure_singleton 0
  filter_upwards [h0] with ω hω hlt
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hω) (le_of_lt hlt) hee

/-- `∑|a_n|² ≤ 2^{2β}/(c₀c_f) ∑|c_n|² K^{2β}` from the lower power bound on `|ω| ≤ K` only. -/
theorem sum_tvCoef_sq_le_loc {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {Cr Mr : ℝ} (hCr : 0 < Cr) :
    ∃ c₀ > 0, ∀ f : E → ℝ, DensityRatio f Cr Mr → ∀ {cf β K L : ℝ}, 0 < cf → 0 ≤ β → 1 ≤ K →
      (∀ ω : E, ‖ω‖ ≤ K → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → ∀ (S : Finset (Fin d → ℤ)),
      (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ c : (Fin d → ℤ) → ℂ,
      ∑ n ∈ S, ‖tvCoef f χ L c n‖ ^ 2 ≤ (2 : ℝ) ^ (2 * β) / (c₀ * cf) * (∑ n ∈ S, ‖c n‖ ^ 2) * K ^ (2 * β) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨c₀, hc₀, hq⟩ := qnorm_ge_unif hχ.cplx ⟨x0, by simpa [cplx] using hx0⟩ hCr
  refine ⟨c₀, hc₀, fun f hf cf β K L hcf hβ hK hfl S hS c => ?_⟩
  have hK0 : 0 < K := by linarith
  have hμ : 0 < c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)) := by positivity
  have hqk : ∀ n ∈ S, c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)) ≤
      qnorm f (angFT (cplx χ)) (lat L n) := by
    intro n hn
    have hk := hS n hn
    refine le_trans ?_ (hq f hf _)
    have h1 : (2 * K) ^ (-(2 * β)) ≤ (1 + ‖lat L n‖) ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    calc c₀ * cf * (2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β))
        = c₀ * (cf * ((2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)))) := by ring
      _ ≤ c₀ * (cf * (1 + ‖lat L n‖) ^ (-(2 * β))) := by gcongr
      _ ≤ c₀ * f (lat L n) := by gcongr; exact hfl _ hk
  refine (sum_norm_div_sqrt_sq_le S c _ hμ hqk).trans (le_of_eq ?_)
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg hK0.le]
  have : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  have : 0 < K ^ (2 * β) := by positivity
  field_simp

/-- **`close_b_tv` with the lower power bound only on `|ω| ≤ K`**; `C₀, c₀` depend only on `χ, C_r, M_r`. -/
theorem close_b_tv_loc {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {Cr Mr : ℝ} (hCr : 0 < Cr) :
    ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → E)
    (u : ι → E → ℝ) (K₁ : Set E) (h CW κ : ℝ) (m : ℕ),
    IsLPRWeights t u K₁ h CW κ m → 1 ≤ d →
    ∀ (a0 : Fin d → ℝ) {L : ℝ}, 0 < L → (∀ x, |χ x| ≤ 1) → Function.support χ ⊆ cube a0 L →
    (∀ x, x ∉ K₁ → χ x = 0) →
    ∀ {K lam β cf Cf CG N : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → (d : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + d → (d : ℝ) + 2 * β ≤ N →
    (∀ ζ, ‖angFT (cplx χ) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ (c : (Fin d → ℤ) → ℂ)
    {f : E → ℝ}, DensityRatio f Cr Mr → 0 < cf →
    (∀ ω : E, ‖ω‖ ≤ K → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (f ω) *
          ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := close_b_ratio.{u} (d := d)
  obtain ⟨c₀, hc₀, hsum⟩ := sum_tvCoef_sq_le_loc hχ hne hCr
  refine ⟨C₀, c₀, hC₀, hc₀, fun t u K₁ h CW κ m hW hd a0 L hL h1 hsupp hK₁ K lam β cf Cf CG N hK hlam
    hΩh hβ hβm hN hGb S hS c f hf hcf hfl hfu => ?_⟩
  have hβ0 : 0 ≤ β := by have : (0 : ℝ) ≤ d := by positivity
                         linarith
  refine (hb t u K₁ h CW κ m hW hd a0 hL hχ.smooth.continuous h1 hsupp hK₁
    hχ.cplx.continuous_angFT.measurable hK hlam hΩh hβ hβm hN hGb S (tvCoef f χ L c) hS
    (card_lat_le_rpow hL hK hS) (hsum f hf hcf hβ0 hK hfl S hS c) hf.meas (fun ω => (hf.pos ω).le)
    hfu).trans (le_of_eq ?_)
  unfold closeEps2
  congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **`nlsparse_a_L2` with the lower bound only on `|ω| ≤ K`**, constants independent of `β, c_f, C_f`. -/
theorem nlsparse_a_L2_loc {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg a N : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (M : ℝ) (hM : 0 ≤ M) (CW : ℝ) (m : ℕ) :
    ∃ C C₀ c₀ CG : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 ≤ CG ∧
    ∀ {β cf Cf : ℝ}, (d : ℝ) < 2 * β → 2 * β < 2 * (m : ℝ) + 2 + d → (d : ℝ) + 2 * β ≤ N → 0 < cf →
    ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {K lam : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 →
      (∀ ω : E, ‖ω‖ ≤ K → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) → ∀ (S : Finset (Fin d → ℤ)),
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
  obtain ⟨C, hC, hsig'⟩ := nlsparse_signal_L2.{u} (Cg := Cg) hCr hχ hne ha M hM
  obtain ⟨C₀, c₀, hC₀, hc₀, hcl⟩ := close_b_tv_loc.{u} hχ hne hCr
  obtain ⟨CG, hCG, hGb⟩ := hχ.cplx.decay N
  refine ⟨C, C₀, c₀, CG, hC, hC₀, hc₀, hCG, fun {β cf Cf} hβ hβm hN hcf g hf hg hev hgu {ι} _ t u K₁ h κ hW hχK
    K lam hK hlam hΩh hgl S hS R K₀ ρ ρ' hR hRK hK₀ hρ hρ' hSK hrow hrow' => ?_⟩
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

/-- **`closeEps2` uniformly over `β ∈ [b₁, b₂]`**: with the low-frequency term `X ≥ 0` and `λ ≥ 1`,
`closeEps2(β) ≤ 2^{2b₂}/(c₀c_f) (c₁ X + c₂ λ^{-2b₁})` with `c₁, c₂` the constants at `b₂` resp. `b₁`. -/
theorem closeEps2_le_unif (hd : 1 ≤ d) (m : ℕ) {CW L c₀ C₀ cf Cf CG N β b₁ b₂ χ2 h K lam : ℝ}
    (hCW : 0 ≤ CW) (hL : 0 < L) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hcf : 0 < cf) (hCf : 0 ≤ Cf) (hχ2 : 0 ≤ χ2)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (h1β : b₁ ≤ β) (hβ2 : β ≤ b₂)
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hlam : 1 ≤ lam) :
    closeEps2 d m CW L c₀ C₀ cf Cf CG N β χ2 h K lam ≤
      (2 : ℝ) ^ (2 * b₂) / (c₀ * cf) *
        (Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * χ2 * L ^ d *
            ballRpowConst E (2 * (m : ℝ) + 2 - 2 * b₂) *
            ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
          (2 * 3 ^ d * dyadicSum d b₁ * Cf * C₀ * CW * L ^ d +
            (L / Real.pi + 1) ^ d *
              (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)) *
            lam ^ (-(2 * b₁))) := by
  unfold closeEps2
  have hb : ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β) ≤ ballRpowConst E (2 * (m : ℝ) + 2 - 2 * b₂) :=
    ballRpowConst_anti hd (by linarith) (by linarith)
  have hds : dyadicSum d β ≤ dyadicSum d b₁ := dyadicSum_anti hb₁ h1β
  have hlb : lam ^ (-(2 * β)) ≤ lam ^ (-(2 * b₁)) :=
    Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  have h2 : (2 : ℝ) ^ (2 * β) ≤ 2 ^ (2 * b₂) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hdc := decayConst_nonneg (V := E) N
  have hbr := ballRpowConst_nonneg (V := E) (2 * (m : ℝ) + 2 - 2 * β)
  have hdsn := dyadicSum_nonneg d β
  have hdsn1 := dyadicSum_nonneg d b₁
  have hbr2 := ballRpowConst_nonneg (V := E) (2 * (m : ℝ) + 2 - 2 * b₂)
  have hlam0 : 0 < lam := by linarith
  have hX : 0 ≤ (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) := by positivity
  have hin : Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * χ2 * L ^ d *
        ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β) *
        ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
      (2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d * (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)) *
        lam ^ (-(2 * β)) ≤
      Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * χ2 * L ^ d *
        ballRpowConst E (2 * (m : ℝ) + 2 - 2 * b₂) *
        ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
      (2 * 3 ^ d * dyadicSum d b₁ * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d * (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)) *
        lam ^ (-(2 * b₁)) := by
    gcongr
  have hin0 : 0 ≤ Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * χ2 * L ^ d *
        ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β) *
        ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))) +
      (2 * 3 ^ d * dyadicSum d β * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d * (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N)) *
        lam ^ (-(2 * β)) := by positivity
  calc _ ≤ (2 : ℝ) ^ (2 * b₂) / (c₀ * cf) * _ := by gcongr
    _ ≤ _ := by gcongr

set_option maxHeartbeats 4000000 in
/-- **`lem:nlsparse`(a), signal part with rate, uniform over `β ∈ [b₁, b₂]`, with the lower power bound only on
`|ω| ≤ K`**: `nlsparse_a_rate` with `C` chosen before `β` and `g` (`d < 2b₁`, `2b₂ < 2m + 2 + d`,
`d + 2b₂ ≤ N`, `b₋ ≤ b₁`). -/
theorem nlsparse_a_rate_unif {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hd : 1 ≤ d) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr Cg cf Cf a N b₁ b₂ : ℝ} (hCr : 0 < Cr) (ha : Mr ≤ a) (CW : ℝ) (m : ℕ)
    (hb₁ : (d : ℝ) < 2 * b₁) (hb₂ : 2 * b₂ < 2 * (m : ℝ) + 2 + d) (hN : (d : ℝ) + 2 * b₂ ≤ N)
    (hcf : 0 < cf) {bm κ₂ M : ℝ} (hbm : 0 < bm) (hbβ : bm ≤ b₁) (hκ : 0 < κ₂) (hMd : (d : ℝ) < M)
    (hκM : κ₂ ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ β : ℝ, b₁ ≤ β → β ≤ b₂ →
    ∀ g : E → ℝ, DensityRatio g Cr Mr → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {Lsc K K₀ : ℝ} (R : ℕ), 1 ≤ Lsc → 1 ≤ K →
      (∀ ω : E, ‖ω‖ ≤ K → cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g ω) →
      2 ≤ Lsc ^ (κ₂ / bm) → Lsc ^ (κ₂ / bm) * K * h ≤ 1 →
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
    nlsparse_a_L2_loc.{u} (Cg := Cg) (N := N) hχ hne hd a0 hL h1 hsupp hCr ha M hM0 CW m
  obtain ⟨Ce, hCe, he⟩ := taperErr_le hχ Cr Cg a hM0
  obtain ⟨Cl, hCl, hlat⟩ := lat_sep_rows (d := d) hMd
  set A' : ℝ := (2 : ℝ) ^ (2 * b₂) / (c₀ * cf)
  set c1 : ℝ := Cf * max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) ^ 2 * (∫ x, χ x ^ 2) * L ^ d *
        ballRpowConst (EuclideanSpace ℝ (Fin d)) (2 * (m : ℝ) + 2 - 2 * b₂)
  set c2 : ℝ := 2 * 3 ^ d * dyadicSum d b₁ * Cf * C₀ * CW * L ^ d +
        (L / Real.pi + 1) ^ d *
          (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst (EuclideanSpace ℝ (Fin d)) N)
  have hA'0 : 0 ≤ A' := by positivity
  set B := max (max (2 * Ce) (Cl * (2 * Real.pi / L) ^ (-M))) (Real.sqrt (A' * (|c1| + |c2|)))
  have hB : 0 ≤ B := le_max_of_le_right (Real.sqrt_nonneg _)
  obtain ⟨Kf, hKf, hfar⟩ := far_rate hB hCs
  refine ⟨Kf, hKf, fun β hβ1 hβ2 g hf hg hev hgu {ι} _ t u K₁ h κ hW hχK Lsc K K₀ R hL1 hK hgl hlam hΩh hlow
    hK₀ hRK hR S hSK hSK₀ hdiv hhalf => ?_⟩
  intro p p'
  have hβ : (d : ℝ) < 2 * β := by linarith
  have hβm : 2 * β < 2 * (m : ℝ) + 2 + d := by linarith
  have hNβ : (d : ℝ) + 2 * β ≤ N := by linarith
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
  have key := hA hβ hβm hNβ hcf g hf hg hev hgu t u K₁ h κ hW hχK hK hlam hΩh hgl S hSK hLsc0.le hK₀ hK₀0 hρ0
    hρ0 hSK₀ hrow (hrow' hhalf)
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
    have hCW := hW.CW_nonneg
    have hCf : 0 ≤ Cf := by
      have h0 := (hf.pos 0).le.trans (hgu 0)
      have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * β)) := by positivity
      by_contra hc; push Not at hc; nlinarith
    have hlam0 : 0 < lam := by linarith
    have hlo0 : 0 ≤ (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) := by positivity
    have hhi : lam ^ (-(2 * b₁)) ≤ x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLsc0.le, ← Real.rpow_mul hLsc0.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have : 1 ≤ b₁ / bm := (one_le_div hbm).2 hbβ
      have e1 : κ₂ / bm * -(2 * b₁) = -(2 * κ₂ * (b₁ / bm)) := by ring
      rw [e1]; push_cast; nlinarith
    have hlo : (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) ≤ x ^ 2 := by
      refine hlow.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLsc0.le]; push_cast; ring_nf
    have hU := closeEps2_le_unif (CG := CG) (N := N) (h := h) (K := K) (lam := lam) (β := β) (χ2 := ∫ x, χ x ^ 2) hd m hCW hL hc₀ hC₀ hcf hCf
      (integral_nonneg fun x => sq_nonneg _) hb₁ hb₂ hβ1 hβ2 hh0 (by linarith) (by linarith : (1 : ℝ) ≤ lam)
    have hE : closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam ≤ A' * (|c1| + |c2|) * x ^ 2 :=
      hU.trans (two_terms_le hA'0 hlo0 hlo (by positivity) hhi)
    calc Real.sqrt (closeEps2 d m CW L c₀ C₀ cf Cf CG N β (∫ x, χ x ^ 2) h K lam)
        ≤ Real.sqrt (A' * (|c1| + |c2|) * x ^ 2) := Real.sqrt_le_sqrt hE
      _ = Real.sqrt (A' * (|c1| + |c2|)) * x := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx0]
      _ ≤ B * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end GaussianLean.Taper
