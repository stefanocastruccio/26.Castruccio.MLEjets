import Mathlib
import MLEJets.Skeleton.LikThm

/-!
# Skeleton of Part 1 (general designs): `supp/part1.tex` and main-text `sections/part1.tex`

Conditional verification (class 2) of the application statements of Part 1 from the tool statements of
`MLEJets.Skeleton.Tools`, plus the finite-dimensional and scalar steps proved outright (class 1): the constants of
`thm:designs`, the information/norming algebra behind `pa-lem:verify` and `cor:verify`(a), the divergence arithmetic of
`lem:gdkl`, and the squeeze arguments of `gd-cor:universal` and `gd-cor:intermediate`.

The Part 1 setting is the structure `Model`: an experiment `E` in local coordinates for the norming `Δ`, its
representation data `R`, the Fisher information `Iₙ`, and the assumptions of the main text as `Prop`s; the
assumptions whose content is a statement about `Iₙ`, `Γₙ` or the divergences (`ass:info`, the divergence part of
`ass:ident`) are stated faithfully, the others (`ass:ellip`, `ass:score`, `ass:design`) are opaque and are used only as
inputs of the named hypothesis `VerifyLemma` (`pa-lem:verify`).
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Constants of `thm:designs` and `gd-cor:rates` (class 1) -/

/-- The constant `κ_j` of `thm:designs`(b) (intermediate order `γ < d/2`). -/
noncomputable def kappaInt (D A S B₁ γ : ℝ) (d : ℕ) : ℝ :=
  D * A * S / (2 * (2 * Real.pi) ^ d * (d - 2 * γ)) * ((2 * Real.pi) ^ d / (D * B₁)) ^ (1 - 2 * γ / d)

/-- `gd-cor:rates`(b) ⇒ `thm:designs`(b), the constant: the bathtub bound `½ (|D|/(2π)^d) A ∫_{ρ≤|ω|≤R'}|ω|^{-2γ}` with
the annulus integral `|S^{d-1}| R'^{d-2γ}/(d-2γ)` and `R'^d = V_n/|B₁|`, `V_n = (2π)^d n/|D|`, equals `κ_j n^{1-2γ/d}`. -/
theorem rates_b_constant (D A S B₁ γ n : ℝ) (d : ℕ) (hd : 0 < d) (hD : 0 < D) (hB : 0 < B₁) (hn : 0 < n) :
    (D / (2 * Real.pi) ^ d) / 2 * A * (S / (d - 2 * γ) * ((2 * Real.pi) ^ d * n / (D * B₁)) ^ ((d - 2 * γ) / d)) =
      kappaInt D A S B₁ γ d * n ^ (1 - 2 * γ / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hexp : ((d : ℝ) - 2 * γ) / d = 1 - 2 * γ / d := by field_simp
  rw [hexp, show (2 * Real.pi) ^ d * n / (D * B₁) = ((2 * Real.pi) ^ d / (D * B₁)) * n by ring,
    Real.mul_rpow (by positivity) hn.le]
  unfold kappaInt
  field_simp

/-- `gd-cor:rates`(c) ⇒ `thm:designs`(c), the constant: `½(|D|/(2π)^d) A |S^{d-1}| · (1/d) = |D|A|S^{d-1}|/(2d(2π)^d)`
(the annulus integral is `|S^{d-1}| log(R'/ρ)` with `log R' = (1/d) log n + O(1)`). -/
theorem rates_c_constant (D A S : ℝ) (d : ℕ) (hd : 0 < d) :
    (D / (2 * Real.pi) ^ d) / 2 * A * S * (1 / d) = D * A * S / (2 * d * (2 * Real.pi) ^ d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- Matérn range in `d = 4` (`thm:designs` discussion, `gd-rem:numbers`, `ex:gdmatern`): with `A = β²`, `|S³| = 2π²`,
`κ = |D|β²/(64π²)`, and the minimax bound `2d(2π)^d/(|D| A |S^{d-1}|) = 64π²/(|D|β²)`. -/
theorem matern_d4_constants (D β : ℝ) (hD : 0 < D) (hβ : β ≠ 0) :
    D * β ^ 2 * (2 * Real.pi ^ 2) / (2 * 4 * (2 * Real.pi) ^ 4) = D * β ^ 2 / (64 * Real.pi ^ 2) ∧
    2 * 4 * (2 * Real.pi) ^ 4 / (D * β ^ 2 * (2 * Real.pi ^ 2)) = 64 * Real.pi ^ 2 / (D * β ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

/-- `cor:verify`(a) and `thm:designs`(c) give the same constant: `κ_j = |D|𝒜_{jj}/(2d(2π)^d)` with
`𝒜_{jj} = ∫_{S^{d-1}}σ_j²` equals `|D|A_J|S^{d-1}|/(2d(2π)^d)` when `σ_j² ≡ A_J` (i.e. `𝒜_{jj} = A_J |S^{d-1}|`). -/
theorem verify_designs_constant (D A S 𝒜 : ℝ) (d : ℕ) (h𝒜 : 𝒜 = A * S) :
    D * 𝒜 / (2 * d * (2 * Real.pi) ^ d) = D * A * S / (2 * d * (2 * Real.pi) ^ d) := by
  rw [h𝒜]; ring

/-! ## `thm:designs`(a), `gd-cor:universal`, `gd-cor:intermediate` (class 2) -/

/-- **`thm:designs`(a)** from `gd-thm:bound`(a) (named input: the Bessel equality `(Iₙ)_{ττ} = ½∫s_τ² dμ_T` when
`s_τ` is constant, `gd-lem:bessel`(c)) and `μ_T(ℝ^d) = n` (`gd-lem:bessel`(a)), with `s_τ = 1`. -/
theorem designs_a {Iττ μtot n : ℝ} (hBessel : Iττ = (1 / 2) * 1 ^ 2 * μtot) (hmass : μtot = n) : Iττ = n / 2 := by
  rw [hBessel, hmass]; ring

/-- **`gd-cor:universal`** (and `thm:designs`(c)), class 2: from `gd-thm:lower` (`liminf I^eff/log n ≥ κ`, named input
`hlow`), `gd-cor:rates`(c) (`limsup I_{JJ}/log n ≤ κ`, named input `hup`) and `I^eff ≤ I_{JJ}` (Schur complement),
both ratios converge to `κ`. -/
theorem gd_cor_universal {Ieff IJJ ℓ : ℕ → ℝ} {κ : ℝ} (hℓ : Tendsto ℓ atTop atTop)
    (hle : ∀ n, Ieff n ≤ IJJ n)
    (hlow : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (κ - ε) * ℓ n ≤ Ieff n)
    (hup : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, IJJ n ≤ (κ + ε) * ℓ n) :
    Tendsto (fun n => IJJ n / ℓ n) atTop (𝓝 κ) ∧ Tendsto (fun n => Ieff n / ℓ n) atTop (𝓝 κ) := by
  have key : ∀ X : ℕ → ℝ, (∀ n, Ieff n ≤ X n) → (∀ n, X n ≤ IJJ n) → Tendsto (fun n => X n / ℓ n) atTop (𝓝 κ) := by
    intro X h1 h2
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hlow ((κ - a) / 2) (by linarith), hℓ.eventually_gt_atTop 0] with n hn hpos
      rw [lt_div_iff₀ hpos]
      have h3 := h1 n
      nlinarith
    · intro b hb
      filter_upwards [hup ((b - κ) / 2) (by linarith), hℓ.eventually_gt_atTop 0] with n hn hpos
      rw [div_lt_iff₀ hpos]
      have h3 := h2 n
      nlinarith
  exact ⟨key IJJ hle (fun _ => le_rfl), key Ieff (fun _ => le_rfl) hle⟩

/-- **`gd-cor:intermediate`** (and the lower bound of `thm:designs`(b)), class 2: from the upper bound
`Iₙ ≤ C n^α` (`gd-cor:rates`(b), `α = 1 - 2γ_j/d`) and, for every `ε > 0`, a lower bound `Iₙ ≥ c n^{α-ε}` (proof of
`gd-thm:lower` with Construction 2 of degree `m` large, `a = 2d/(m+1+d) → 0`), `log Iₙ / log n → α`. -/
theorem gd_cor_intermediate {I : ℕ → ℝ} {α C : ℝ} (hC : 0 < C)
    (hup : ∀ᶠ n : ℕ in atTop, I n ≤ C * (n : ℝ) ^ α)
    (hlow : ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (α - ε) ≤ I n) :
    Tendsto (fun n : ℕ => Real.log (I n) / Real.log n) atTop (𝓝 α) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c, hc, hev⟩ := hlow ((α - a) / 2) (by linarith)
    have hc0 : Tendsto (fun n : ℕ => Real.log c / Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    filter_upwards [hev, hlog.eventually_gt_atTop 0, (tendsto_order.1 hc0).1 (-((α - a) / 2)) (by linarith),
      eventually_gt_atTop 0] with n hn hpos hsmall hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hIpos : 0 < I n := lt_of_lt_of_le (by positivity) hn
    have h1 : Real.log c + (α - (α - a) / 2) * Real.log n ≤ Real.log (I n) := by
      have := Real.log_le_log (by positivity) hn
      rwa [Real.log_mul hc.ne' (by positivity), Real.log_rpow hn0'] at this
    rw [lt_div_iff₀ hpos]
    rw [lt_div_iff₀ hpos] at hsmall
    nlinarith
  · intro b hb
    have hC0 : Tendsto (fun n : ℕ => Real.log C / Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    obtain ⟨c, hc, hev⟩ := hlow 1 one_pos
    filter_upwards [hup, hev, hlog.eventually_gt_atTop 0, (tendsto_order.1 hC0).2 (b - α) (by linarith),
      eventually_gt_atTop 0] with n hn hn2 hpos hsmall hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hIpos : 0 < I n := lt_of_lt_of_le (by positivity) hn2
    have h1 : Real.log (I n) ≤ Real.log C + α * Real.log n := by
      have := Real.log_le_log hIpos hn
      rwa [Real.log_mul hC.ne' (by positivity), Real.log_rpow hn0'] at this
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hpos] at hsmall
    nlinarith

/-! ## Norming algebra (class 1): `ass:info` ⇒ `pa-lem:verify`(i)–(ii); `cor:verify`(a); `prop:quorders` -/

lemma quad_diag_conj {q : ℕ} (Δ : Fin q → ℝ) (I : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) :
    quad (diagonal Δ * I * diagonal Δ) u = quad I (fun a => Δ a * u a) := by
  unfold quad
  have hd : ∀ v : Fin q → ℝ, diagonal Δ *ᵥ v = fun a => Δ a * v a := fun v => funext (mulVec_diagonal Δ v)
  rw [← mulVec_mulVec, ← mulVec_mulVec, hd u, hd]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- A positive semidefinite matrix with unit diagonal has `xᵀMx ≤ q|x|²` (from `2xₐx_bM_{ab} ≤ xₐ² + x_b²`): the upper
eigenvalue bound in `pa-lem:verify`(i) for `Δ = diag(Iₙ)^{-1/2}`. -/
theorem quad_le_of_psd_unit_diag {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosSemidef) (hd : ∀ a, M a a = 1)
    (x : Fin q → ℝ) : quad M x ≤ q * (x ⬝ᵥ x) := by
  have hsym : ∀ a b, M b a = M a b := fun a b => by
    have := hM.1.apply a b; simpa using this
  have key : ∀ a b, 2 * (x a * M a b * x b) ≤ x a ^ 2 + x b ^ 2 := by
    intro a b
    have h := hM.dotProduct_mulVec_nonneg (Pi.single a (x a) - Pi.single b (x b))
    have hid : (Pi.single a (x a) - Pi.single b (x b)) ⬝ᵥ (M *ᵥ (Pi.single a (x a) - Pi.single b (x b))) =
        x a ^ 2 * M a a - x a * x b * M a b - x b * x a * M b a + x b ^ 2 * M b b := by
      simp [mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single]; ring
    simp only [star_trivial] at h
    rw [hid, hd, hd, hsym a b] at h
    nlinarith
  have hq : quad M x = ∑ a, ∑ b, x a * M a b * x b := by
    simp [quad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hsum : 2 * quad M x ≤ ∑ a : Fin q, ∑ b : Fin q, (x a ^ 2 + x b ^ 2) := by
    rw [hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => key a b
  have hcalc : ∑ a : Fin q, ∑ b : Fin q, (x a ^ 2 + x b ^ 2) = 2 * q * (x ⬝ᵥ x) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      dotProduct, ← Finset.mul_sum]
    simp only [← sq]
    ring
  linarith

/-- If `Γₙ → Γ` entrywise and `xᵀΓx ≥ 2c|x|²`, then eventually `xᵀΓₙx ≥ c|x|²` for all `x`. -/
theorem eig_lower_of_tendsto {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hconv : ∀ a b, Tendsto (fun n => Γn n a b) atTop (𝓝 (Γ a b))) {c : ℝ} (hc : 0 < c)
    (hΓ : ∀ x, 2 * c * (x ⬝ᵥ x) ≤ quad Γ x) : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ quad (Γn n) x := by
  set ε := c / (q + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ n in atTop, ∀ a b, |Γn n a b - Γ a b| ≤ ε := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    have := (hconv a b).sub_const (Γ a b)
    rw [sub_self] at this
    filter_upwards [(Metric.tendsto_nhds.1 this) ε hεpos] with n hn
    rw [Real.dist_eq, sub_zero] at hn; exact hn.le
  filter_upwards [hev] with n hn x
  have hq : ∀ M : Matrix (Fin q) (Fin q) ℝ, quad M x = ∑ a, ∑ b, x a * M a b * x b := fun M => by
    simp [quad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hdiff : |quad (Γn n) x - quad Γ x| ≤ ε * (∑ a, |x a|) ^ 2 := by
    rw [hq, hq, ← Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have : x a * Γn n a b * x b - x a * Γ a b * x b = (Γn n a b - Γ a b) * (x a * x b) := by ring
    rw [this, abs_mul, abs_mul]
    have h1 := hn a b
    have h2 : 0 ≤ |x a| * |x b| := by positivity
    calc |Γn n a b - Γ a b| * (|x a| * |x b|) ≤ ε * (|x a| * |x b|) := mul_le_mul_of_nonneg_right h1 h2
      _ = ε * (|x a| * |x b|) := rfl
  have hcs : (∑ a, |x a|) ^ 2 ≤ q * (x ⬝ᵥ x) := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
    simpa [dotProduct, sq_abs, sq] using this
  have hxx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct]; exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hεq : ε * q ≤ c := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have := (abs_le.1 hdiff).1
  have h2 := hΓ x
  nlinarith [mul_le_mul_of_nonneg_left hcs hεpos.le]

/-- **`cor:verify`(a), rescaling step** (class 1): if `ΔₙIₙΔₙ → Γ` entrywise with `Δₙ > 0` and `Γ` has unit
diagonal, then `Δₙ' = diag(Iₙ)^{-1/2}` satisfies `Δₙ'/Δₙ → 1` and `Δₙ'IₙΔₙ' → Γ`. -/
theorem rescale_diag {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {Δ : ℕ → Fin q → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΔ : ∀ n a, 0 < Δ n a) (hconv : ∀ a b, Tendsto (fun n => Δ n a * I n a b * Δ n b) atTop (𝓝 (Γ a b)))
    (hdiag : ∀ a, Γ a a = 1) :
    (∀ a, Tendsto (fun n => (1 / √(I n a a)) / Δ n a) atTop (𝓝 1)) ∧
    ∀ a b, Tendsto (fun n => (1 / √(I n a a)) * I n a b * (1 / √(I n b b))) atTop (𝓝 (Γ a b)) := by
  have hρ : ∀ n a, (1 / √(I n a a)) / Δ n a = 1 / √(Δ n a * I n a a * Δ n a) := by
    intro n a
    have h : Δ n a * I n a a * Δ n a = Δ n a ^ 2 * I n a a := by ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hΔ n a).le]
    field_simp
  have hlim : ∀ a, Tendsto (fun n => (1 / √(I n a a)) / Δ n a) atTop (𝓝 1) := by
    intro a
    simp_rw [hρ]
    have hc : ContinuousAt (fun x : ℝ => 1 / √x) 1 :=
      (continuousAt_const.div Real.continuous_sqrt.continuousAt (by simp))
    have := hc.tendsto.comp ((hconv a a).trans (by rw [hdiag a]))
    simpa [Function.comp_def] using this
  refine ⟨hlim, fun a b => ?_⟩
  have heq : ∀ n, (1 / √(I n a a)) * I n a b * (1 / √(I n b b)) =
      ((1 / √(I n a a)) / Δ n a) * ((1 / √(I n b b)) / Δ n b) * (Δ n a * I n a b * Δ n b) := by
    intro n
    have ha := (hΔ n a).ne'; have hb := (hΔ n b).ne'
    field_simp
  simp_rw [heq]
  simpa using ((hlim a).mul (hlim b)).mul (hconv a b)

/-- **`prop:quorders`, last step** (class 1): from `vᵀIv ≥ c∑ₐvₐ²Jₐ` (the lower bound) and `I_{aa} ≤ C Jₐ` (Bessel), the
normalized information `Γ = ΔIΔ`, `Δ = diag(I)^{-1/2}`, has smallest eigenvalue at least `c/C`: `ass:info`. -/
theorem quorders_info {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} {J : Fin q → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hJ : ∀ a, 0 < J a) (hlow : ∀ v, c * ∑ a, v a ^ 2 * J a ≤ quad I v) (hdiag : ∀ a, I a a ≤ C * J a)
    (hpos : ∀ a, 0 < I a a) (u : Fin q → ℝ) :
    c / C * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(I a a)) * I * diagonal (fun a => 1 / √(I a a))) u := by
  rw [quad_diag_conj]
  refine le_trans ?_ (hlow _)
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsq : (1 / √(I a a) * u a) ^ 2 * J a = u a ^ 2 * (J a / I a a) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (hpos a).le]; field_simp
  rw [hsq]
  have : 1 / C ≤ J a / I a a := by
    rw [div_le_div_iff₀ hC (hpos a)]; linarith [hdiag a]
  have hu : 0 ≤ u a ^ 2 := sq_nonneg _
  calc c / C * (u a * u a) = c * (u a ^ 2 * (1 / C)) := by ring
    _ ≤ c * (u a ^ 2 * (J a / I a a)) := by gcongr

/-! ## `lem:gdkl`: the final arithmetic (class 1) -/

/-- **`lem:gdkl`, last display**: from `tr(E²) ≥ ½n c_τ² + c'|θ-θ₀|² log n - C`, `|c_τ| ≥ c|τ-τ₀|`, and the local
coordinates `u_τ² = (n/2)(τ-τ₀)²`, `u_j² = κ_j log n (θ_j - θ₀ⱼ)²` with `κ_j ≤ K`, `tr(E²) ≥ c''|u|² - C`. -/
theorem gdkl_combine {p : ℕ} {tr n ℓ cτ dτ c c' C K : ℝ} {dθ κ : Fin p → ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hK : 0 < K)
    (hκ : ∀ j, 0 ≤ κ j ∧ κ j ≤ K) (hℓ : 0 ≤ ℓ) (hn : 0 ≤ n)
    (htr : (1 / 2) * n * cτ ^ 2 + c' * (∑ j, dθ j ^ 2) * ℓ - C ≤ tr) (hcτ : c * |dτ| ≤ |cτ|) :
    min (c ^ 2) (c' / K) * ((n / 2) * dτ ^ 2 + ∑ j, κ j * ℓ * dθ j ^ 2) - C ≤ tr := by
  have h1 : c ^ 2 * dτ ^ 2 ≤ cτ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hcτ 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have h2 : (c' / K) * ∑ j, κ j * ℓ * dθ j ^ 2 ≤ c' * (∑ j, dθ j ^ 2) * ℓ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hκ j).2
    have hd : 0 ≤ dθ j ^ 2 := sq_nonneg _
    have : c' / K * (κ j * ℓ * dθ j ^ 2) = c' * (κ j / K) * (ℓ * dθ j ^ 2) := by ring
    rw [this]
    have hk : κ j / K ≤ 1 := by rw [div_le_one hK]; exact (hκ j).2
    have : c' * (κ j / K) * (ℓ * dθ j ^ 2) ≤ c' * 1 * (ℓ * dθ j ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hc'.le) (by positivity)
    linarith
  have hS : 0 ≤ ∑ j, κ j * ℓ * dθ j ^ 2 :=
    Finset.sum_nonneg fun j _ => by have := (hκ j).1; positivity
  have hm1 : min (c ^ 2) (c' / K) ≤ c ^ 2 := min_le_left _ _
  have hm2 : min (c ^ 2) (c' / K) ≤ c' / K := min_le_right _ _
  have h3 : min (c ^ 2) (c' / K) * ((n / 2) * dτ ^ 2) ≤ (1 / 2) * n * cτ ^ 2 := by
    have : 0 ≤ (n / 2) * dτ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hm1 this]
  have h4 : min (c ^ 2) (c' / K) * ∑ j, κ j * ℓ * dθ j ^ 2 ≤ c' * (∑ j, dθ j ^ 2) * ℓ :=
    (mul_le_mul_of_nonneg_right hm2 hS).trans h2
  nlinarith

/-! ## The Part 1 model, `pa-lem:verify` as a named hypothesis, and the likelihood theorems -/

section Model

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- The conditional setting of Part 1 (`sec:gdconditional`), for a design `Tₙ` without noise. -/
structure Model (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (q : ℕ) (N : Type*) (d : ℕ) where
  E : Exper Ω q N
  R : Rep q N d
  O : Opq Ω q N
  /-- Fisher information `Iₙ` for `ϑ` at the truth -/
  I : ℕ → Matrix (Fin q) (Fin q) ℝ
  /-- the norming `Δₙ` of the local coordinates of `E` -/
  Δ : ℕ → Fin q → ℝ
  /-- `∫_{|ω| ≤ n^{1/d}} mₐ² dω` -/
  Jm : ℕ → Fin q → ℝ
  /-- `tr(E_u²) = ‖Π r_{u,η₀} Π‖²_HS` -/
  trE2 : ℕ → (Fin q → ℝ) → ℝ
  /-- the open convex set `H'` of `ass:score` -/
  H' : Set N
  /-- `𝒰ₙ = Δ⁻¹(U - ϑ₀)` (`U` of `ass:score`), `Uₙ = Δ⁻¹(Θ - ϑ₀)`, `𝒰ₙ' = Δ⁻¹(Θ₁ - ϑ₀)` (`Θ₁ ⊃ Θ`) -/
  𝒰 : ℕ → Set (Fin q → ℝ)
  Uθ : ℕ → Set (Fin q → ℝ)
  𝒰θ : ℕ → Set (Fin q → ℝ)
  /-- `ass:ellip` -/
  Ellip : Prop
  /-- `ass:score` on `U × H'` -/
  ScoreA : Prop
  /-- the unknown-smoothness clause of `ass:info` (moment bound `∫m_β⁴dμ_T ≤ Cn`, separation `n^{-C}`; `True` if the
  smoothness is known) -/
  UnkExtra : Prop
  /-- the uniformity clause of `ass:ident` (assumptions `ass:ellip`–`ass:score` on a neighbourhood of `Θ × H`) -/
  IdentUnif : Set N → Prop
  /-- the points of `Tₙ` become dense in `D` -/
  Dense : Prop
  /-- the laws of the field on `D` at `(ϑ₀,η)`, `η ∈ H`, and at the truth are equivalent -/
  Equiv : Set N → Prop

variable (M : Model Ω q N d)

/-- `Γₙ = ΔₙIₙΔₙ` (the link between the experiment and the Fisher information). -/
def GammaLink : Prop := ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n)

/-- `ass:info` (faithful part): `I_{n,aa} ≥ c∫_{|ω|≤n^{1/d}}mₐ²`, smallest eigenvalue of `Γₙ` at least `c`, and the
unknown-smoothness clause. -/
def InfoAss : Prop :=
  (∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, c * M.Jm n a ≤ M.I n a a) ∧
  (∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ quad (M.E.Γ n M.E.η₀) x) ∧ M.UnkExtra

/-- `pa-lem:verify` (i)–(iii) for the norming `Δ`. -/
def Norming : Prop :=
  EigBdd (fun n => M.E.Γ n M.E.η₀) ∧ (∀ a, Tendsto (fun n => M.Δ n a) atTop (𝓝 0)) ∧
  (∃ C, ∀ᶠ n in atTop, ∀ a, M.Δ n a ^ 2 * M.Jm n a ≤ C) ∧ M.UnkExtra

/-- `ass:ident`: `Θ × H` with `H` compact convex with nonempty (relative) interior, uniformity, and
`KL(P_{ϑ,η₀} ‖ P₀) ≥ c|Δ⁻¹(ϑ - ϑ₀)|² - C` on `Θ` (local image `Uθ`). -/
def IdentAss (H : Set N) : Prop :=
  M.IdentUnif H ∧ IsCompact H ∧ Convex ℝ H ∧ M.E.η₀ ∈ H ∧ (intrinsicInterior ℝ H).Nonempty ∧
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c * ‖u‖ ^ 2 - C ≤ M.R.kl₁ n u

/-- **Class 1: `ass:info` ⇒ `pa-lem:verify`(i)–(iii) for `Δ = diag(Iₙ)^{-1/2}`** (last sentence of `pa-lem:verify`):
the eigenvalue upper bound comes from the unit diagonal (`quad_le_of_psd_unit_diag`), `Δₐ → 0` and
`Δₐ²∫mₐ² ≤ C` from the diagonal lower bound and `∫mₐ² → ∞`. -/
theorem info_norming (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hinfo : InfoAss M) : Norming M := by
  obtain ⟨⟨c, hc, hdiag⟩, ⟨c₂, hc₂, heig⟩, hunk⟩ := hinfo
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < M.Jm n a := by
    rw [eventually_all]; intro a; exact (hJ a).eventually_gt_atTop 0
  have hIpos : ∀ᶠ n in atTop, ∀ a, 0 < M.I n a a := by
    filter_upwards [hdiag, hJpos] with n h1 h2 a
    exact lt_of_lt_of_le (mul_pos hc (h2 a)) (h1 a)
  refine ⟨⟨c₂, q, hc₂, ?_⟩, fun a => ?_, ⟨1 / c, ?_⟩, hunk⟩
  · filter_upwards [heig, hIpos] with n h1 h2 x
    refine ⟨h1 x, ?_⟩
    rw [hΓ n]
    apply quad_le_of_psd_unit_diag
    · have := (hpsd n).mul_mul_conjTranspose_same (diagonal (M.Δ n))
      simpa [diagonal_conjTranspose] using this
    · intro a
      rw [mul_diagonal, diagonal_mul, hΔ n a]
      have := h2 a
      have hs : √(M.I n a a) ≠ 0 := (Real.sqrt_pos.2 this).ne'
      field_simp
      rw [Real.sq_sqrt this.le]
  · -- Δₐ ≤ 1/√(c Jₐ) → 0
    have hlim : Tendsto (fun n => 1 / √(c * M.Jm n a)) atTop (𝓝 0) := by
      have : Tendsto (fun n => √(c * M.Jm n a)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((hJ a).const_mul_atTop hc)
      refine (this.inv_tendsto_atTop).congr (fun n => ?_)
      simp [one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun n => by rw [hΔ n a]; positivity
    · filter_upwards [hdiag, hJpos] with n h1 h2
      rw [hΔ n a]
      have := h2 a
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.sqrt_le_sqrt (h1 a)
  · filter_upwards [hdiag, hIpos, hJpos] with n h1 h2 h3 a
    rw [hΔ n a, div_pow, Real.sq_sqrt (h2 a).le, one_pow, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (h2 a) hc]
    linarith [h1 a]

/-- **Named hypothesis `pa-lem:verify`** (Verification). Assumed: its proof uses `lem:gdhs`, `gd-lem:christ` (Landau
bound), `lem:tr-sigma`, `lem:gdsigma` (Wendland's Christoffel bound) and pointwise computations with the score bounds
(class-1-reachable in part, but stated with the opaque representation predicates). The *sets* are explicit.
`main`: (F1)–(F5), (E), (N), (B) on `𝒰ₙ × H_∘` for every compact convex `H_∘ ⊆ H'` containing `η₀`, and `𝒰ₙ` eventually
contains every ball. `global`: under the uniformity of `ass:ident`, the same with `𝒰ₙ' = Δ⁻¹(Θ₁ - ϑ₀)` and `H_∘ = H`,
together with (P) for `Uₙ = Δ⁻¹(Θ - ϑ₀)`, `𝒰ₙ'`, `H`, `H₁`. ((K) is derived below, `allHyp_of_verify`.) -/
structure VerifyLemma : Prop where
  main : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA → Norming M →
    HF1 M.R M.𝒰 Hc ∧ HF2 M.R Hc ∧ HF3 M.R ∧ HF4 M.R (fun n => M.E.Γ n M.E.η₀) ∧ HF5 M.R ∧ HE M.R M.𝒰 Hc ∧
    HN1 M.R M.𝒰 Hc ∧ HN2 M.R M.𝒰 Hc ∧ HB M.R Hc ∧ ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n
  global : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip → M.ScoreA →
    Norming M →
    HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ HF1 M.R M.𝒰θ H ∧ HF2 M.R H ∧ HF3 M.R ∧ HF4 M.R (fun n => M.E.Γ n M.E.η₀) ∧
    HF5 M.R ∧ HE M.R M.𝒰θ H ∧ HN1 M.R M.𝒰θ H ∧ HN2 M.R M.𝒰θ H ∧ HB M.R H

/-- **Named hypothesis `lem:kl-main`(a) / `lem:tr-kl`** (two-sided comparison of both divergences with `tr(E²)` when
the spectrum of `I + E` lies in `[c₁,C₁]`). The eigenvalue form is in the library (`KLComparison.lean`); here it is
assumed in the form linking the abstract divergences `kl₁, kl₂` and `trE2` of the model. -/
def KLComparable : Prop :=
  ∀ c₁ C₁ : ℝ, 0 < c₁ → ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ n u, M.R.F1pt c₁ C₁ n u M.E.η₀ →
    c' * M.trE2 n u ≤ M.R.kl₁ n u ∧ M.R.kl₁ n u ≤ C' * M.trE2 n u ∧
    c' * M.trE2 n u ≤ M.R.kl₂ n u ∧ M.R.kl₂ n u ≤ C' * M.trE2 n u

/-- **`pa-lem:verify`, (K) step, and assembly of all the hypotheses** (class 2): under `ass:ident`, the named
`VerifyLemma` and `KLComparable`, all the hypotheses of `sec:lk-hyp` hold with `Uₙ = Δ⁻¹(Θ - ϑ₀)`, `𝒰ₙ'`, `H`, `H₁`.
Checked here: (K) needs (F1) at `(u,η₀)` for `u ∈ Uₙ`, which holds because `Uₙ ⊆ Uₙ⁺ ⊆ 𝒰ₙ'` (P) and `η₀ ∈ H`; the one
divergence bound of `ass:ident` gives both directions through `tr(E²)`. -/
theorem allHyp_of_verify (hV : VerifyLemma M) (hKL : KLComparable M) {H H₁ : Set N} (hid : IdentAss M H)
    (hH' : H ⊆ M.H') (hH₁ : H₁ ⊆ H) (hcl : IsClosed H₁) (hne : H₁.Nonempty) (hel : M.Ellip) (hsc : M.ScoreA)
    (hnorm : Norming M) : AllHyp M.E M.R M.Uθ M.𝒰θ H H₁ := by
  obtain ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2, hB⟩ := hV.global H H₁ hid hH' hH₁ hcl hne hel hsc hnorm
  refine ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2, ?_, hB⟩
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h1
  obtain ⟨c', C', hc', hC', hcmp⟩ := hKL c₁ C₁ hc₁
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  obtain ⟨c, C, hc, hkl⟩ := hid.2.2.2.2.2
  have hr : 0 < c' / C' := div_pos hc' hC'
  refine ⟨min c (c' / C' * c), |C| + c' / C' * |C|, lt_min hc (mul_pos hr hc), ?_⟩
  filter_upwards [hF1, hkl, hP.2.2.2.1] with n hF hk hcube u hu
  have hF1u := hF u (hcube (subset_cubeHull _ hu)) M.E.η₀ hη₀
  obtain ⟨hl1, hu1, hl2, hu2⟩ := hcmp n u hF1u
  have hk1 := hk u hu
  have hother := kl_other_direction hc' hC' hk1 hu1 hl2
  have hu2' : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hm1 : min c (c' / C' * c) * ‖u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hu2'
  have hm2 : min c (c' / C' * c) * ‖u‖ ^ 2 ≤ c' / C' * c * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hu2'
  have hC1 : C ≤ |C| := le_abs_self C
  have hC2 : c' / C' * C ≤ c' / C' * |C| := mul_le_mul_of_nonneg_left hC1 hr.le
  have hC3 : 0 ≤ c' / C' * |C| := by positivity
  have hC4 : 0 ≤ |C| := abs_nonneg C
  constructor
  · linarith
  · have : c' / C' * (c * ‖u‖ ^ 2 - C) = c' / C' * c * ‖u‖ ^ 2 - c' / C' * C := by ring
    linarith

end Model


/-! ## The likelihood theorems of Part 1 (class 2) -/

section Theorems

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

lemma dAdm_zero (U : ℕ → Set (Fin q → ℝ)) (H : Set N) : DAdm (fun _ _ _ => (0 : ℝ)) U H :=
  ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
    simp only [sub_self, abs_zero]; positivity⟩

variable (M : Model Ω q N d)

/-- From `pa-lem:verify` (`main`, with `H_∘ ⊆ H'` compact convex containing `H`), the hypotheses of `thm:lk-main`(c)
hold at every `η ∈ H` (via `hypC_of_parts`). -/
theorem hypC_of_verify (hV : VerifyLemma M) (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H) :
    ∀ η ∈ H, HypC M.E M.R η := by
  intro η hη
  obtain ⟨h1, h2, h3, h4, h5, hE, hN1, -, hB, hball⟩ :=
    hV.main Hc hHc.1 hHc.2.1 (hHc.2.2.1 hη₀) hHc.2.2.2 hel hsc hnorm
  exact hypC_of_parts h1 h2 h3 h4 h5 hE hN1 hB hball hHc.2.1 (hHc.2.2.1 hη₀) (hHc.2.2.1 hη)

/-- The chain of `thm:genlan` with `pa-lem:verify`(i)–(iii) (`Norming`) supplied directly: this is also
`thm:gdlan`(b)–(c) (norming `diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `Norming` from `thm:gdlan`(a)) and the LAN parts of
`thm:gdperiodic` (`Norming` from its information part). Class 2. -/
theorem genlan_of_norming [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) := by
  have hc := hypC_of_verify M hV hel hsc hnorm hHc hη₀
  have hloc : Local M.E M.R := (hc _ hη₀).1
  refine ⟨⟨(hLK.a hloc).1, (hLK.a hloc).2.1, (hLK.a hloc).2.2, hLK.a_lam hloc⟩,
    fun η hη => ⟨hLK.c1 η (hc η hη), hLK.c2 η (hc η hη), hLK.c3 η (hc η hη)⟩,
    fun hd => ⟨hF.ii hd hloc, hF.iii H hd (hFH hel hsc) hc⟩⟩

/-- **`thm:genlan`** (Local asymptotic normality), class 2, relative to the named hypotheses `LikThm` (`thm:lk-main`),
`FieldThm` (`thm:lk-field`), `VerifyLemma` (`pa-lem:verify`) and `hFH` (spectral Feldman–Hájek theorem, Skorokhod–
Yadrenko). The norming is `Δₙ = diag(Iₙ)^{-1/2}` (`hΔ`) and `ass:info` gives `pa-lem:verify`(i)–(iii) by the class-1
lemma `info_norming`. `H_∘` is any compact convex set with `H ⊆ H_∘ ⊆ H'` (e.g. the convex hull of `H`).
(a): LAN at the truth, score moments and CLT, minimax/convolution bounds along converging subsequences.
(b): for every `η ∈ H`, `Γₙ(η) - Γₙ → 0`, `Zₙ(η) - Zₙ → 0` in probability, mutual contiguity; if the points become dense,
asymptotic independence and convergence of experiments to the product. -/
theorem genlan [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) :=
  genlan_of_norming M hLK hV hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hHc hη₀ hFH

/-- **`thm:genmle`(a)** (one-step estimator), class 2: for `η* ∈ H`, a pilot with `Δ⁻¹(ϑ̃ - ϑ₀) = O_P(1)` under
`P₀` and an admissible information estimate `Î` (`Δ(Î - Iₙ(ϑ̃,η*))Δ = o_P(1)` under `P₀`), the one-step estimator
`ϑ̂` (`oneStepEst`) satisfies, under every `P_{ϑ₀,η}`, `η ∈ H`, `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)`; it is efficient
(`c5`). -/
theorem genmle_a [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    {ηs : N} (hηs : ηs ∈ H) (T : ∀ n, Ω n → Fin q → ℝ) (hT : BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖))
    (Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ)
    (hI : ∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
      AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hc := hypC_of_verify M hV hel hsc hnorm hHc hη₀
  intro η hη
  have h1 := hLK.b ηs η (hc ηs hηs) (hc η hη) T hT Ihat hI
  exact ⟨h1, (hLK.c5 η η (hc η hη) (hc η hη) _ h1).2⟩

/-- The chain of `thm:genmle`(b) with `Norming` supplied directly: also `thm:gdmle` (with `lem:gdkl` for (K)) and the
MLE part of `thm:gdperiodic`. Class 2. -/
theorem genmle_b_of_norming [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M) (hKL : KLComparable M)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hAllH := allHyp_of_verify M hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hη₀⟩ hel hsc hnorm
  refine ⟨fun H₁ hH₁ S hS => ?_, fun hd S hS => hF.iv _ _ H H hd (hFH hel hsc) hAllH S hS⟩
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm
  have hexp := hLK.d1 _ _ H H₁ hAll (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  refine ⟨hexp, fun η hη => hLK.c5 M.E.η₀ η (hAll.hypC hη₀) (hAll.hypC hη) _ hexp⟩

/-- **`thm:genmle`(b)** (maximum likelihood), class 2: smoothness known, `ass:ident` for `H`; for `H₁ = {η*}` or `H₁ = H`,
every maximizer over `Θ × H₁` satisfies `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`, and is efficient: the
expansion transfers to every `P_{ϑ₀,η}`, `η ∈ H` (`c5`). Joint case with dense points: `η̂` converges to the maximizers of
the field likelihood (`thm:lk-field`(iv)). Checked: (d1) is applied with `H₁ ⊆ H` closed nonempty, (c5) needs the
hypotheses of (c) at `η₀` and at `η`, which `AllHyp.hypC` gives because `H` is convex and contains both. -/
theorem genmle_b [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M) (hKL : KLComparable M)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_of_norming M hLK hV hKL hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hid hH' hFH hηs

/-- **Maximum likelihood with a near and a far region** (class 2): the argument of `prop:qumle` (and of the
unknown-smoothness parts of `prop:qureml`, `thm:semipar`). Inputs: all the hypotheses on the near region `Uₙ^near ⊆ Uₙ`
(`AllHyp`, e.g. from `pa-lem:verify` with `prop:quorders`), the far-region bound `P₀(∃ far point with Lₙ ≥ -M) → 0`
(`cor:far`(b)), and, at a point `(0,η₁)`, `η₁ ∈ H₁`, the Markov bound `P_{ϑ₀,η₁}(Lₙ(0,η₁) < -M) ≤ e^{-M}`. Then every
maximizer over `Uₙ × H₁` has `û = Γₙ⁻¹Zₙ + o_P(1)`. Checked: the lower bound at the feasible point comes from contiguity
`thm:lk-main`(c3) at `η₁` (whose hypotheses hold since `η₁ ∈ H₁ ⊆ H`), then `localize` and `cor_lk_near`. -/
theorem mle_near_far [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N}
    (hLK : LikThm E R O)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ E.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb E η₁ n {ω | E.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel E.L (Pb E E.η₀) U H₁ S) :
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖) := by
  have hP := hAll.1
  have hcη₁ : HypC E R η₁ := hAll.hypC (hP.2.2.2.2.2.2.2.2.1 hη₁)
  have hcontig := (hLK.c3 η₁ hcη₁).2
  have hfeas : BddBelowP (Pb E E.η₀) (fun n ω => E.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hcontig hMarkov
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hin := localize (0, η₁) hx₀ hη₁ hsub hfar hfeas hS
  exact cor_lk_near hLK hAll hsub hS hin

/-- **`cor:verify`(a), `ass:info` part** (class 1): if `ΔₙIₙΔₙ → Γ` (`thm:gdlan`(a), named input) with `Γ` of unit
diagonal and `xᵀΓx ≥ 2c|x|²`, and `Δₙ,ₐ²∫_{|ω|≤n^{1/d}}mₐ² ≤ C` (checked in the proof of `thm:gdlan`), then
`ass:info` holds for `Δₙ' = diag(Iₙ)^{-1/2}`: `I_{n,aa} ≥ (2C)⁻¹∫mₐ²` and the smallest eigenvalue of `Δₙ'IₙΔₙ'` is
eventually at least `c`; moreover `Δₙ'IₙΔₙ' → Γ` (`rescale_diag`). -/
theorem cor_verify_a_info {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {Δ : ℕ → Fin q → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    {Jm : ℕ → Fin q → ℝ} {c C : ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    (hconv : ∀ a b, Tendsto (fun n => Δ n a * I n a b * Δ n b) atTop (𝓝 (Γ a b))) (hdiag : ∀ a, Γ a a = 1)
    (hc : 0 < c) (hΓ : ∀ x, 2 * c * (x ⬝ᵥ x) ≤ quad Γ x) (hC : 0 < C)
    (hJ : ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * Jm n a ≤ C) :
    (∃ c' > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, c' * Jm n a ≤ I n a a) ∧
    (∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤
      quad (diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) x) := by
  obtain ⟨-, hconv'⟩ := rescale_diag hΔ hconv hdiag
  refine ⟨⟨1 / (2 * C), by positivity, ?_⟩, ?_⟩
  · have hev : ∀ᶠ n in atTop, ∀ a, 1 / 2 ≤ Δ n a * I n a a * Δ n a := by
      rw [eventually_all]; intro a
      exact (hconv a a).eventually (lt_mem_nhds (by rw [hdiag a]; norm_num)) |>.mono fun n h => h.le
    filter_upwards [hev, hJ] with n h1 h2 a
    have hΔa := hΔ n a
    have h1a := h1 a
    have h2a := h2 a
    have hsq : 0 < Δ n a ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  · apply eig_lower_of_tendsto _ hc hΓ
    intro a b
    simpa [mul_diagonal, diagonal_mul] using hconv' a b

end Theorems

end GaussianLean.Skeleton.LK
