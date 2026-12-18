import MLEJets.TestVectors
import GaussianLean.Tapers.SpectralRates
import GaussianLean.Tapers.CubeExponentials

/-!
# `lem:tv-sum` (a) and (d)

* `EnvSys`: envelope systems (paragraph before `lem:tv-sum`) for `g = c + g'` on a frequency set `𝒦`;
* `tv_sum_ek`: the continuum analogue of `taper_four`: `e_k(g) = |⟨(g - g(k))ũ_k, ũ_k⟩| ≤ R o(k) + C τ_R m(k)` for
  `k ∈ 𝒦`, `2R ≤ |k|`, `C` depending only on `C_f`, `M_f`, `d`, `χ` (from `ek_le`, `qnorm_ge`);
* `tv_sum_a`: **`lem:tv-sum`(a)**: with `|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)` (`lem:tv-generic`(b), `sigma_sub_le`) and
  `d_k(g) ≤ ε' m(k)`: `|σ_k(g) - g(k)| ≤ R o(k) + C τ_R m(k) + ε' m(k)`;
* `tv_sum_d`: **`lem:tv-sum`(d)**, from `tv_generic_c_full` and (b), (c) (as inequalities on the lattice sums);
* `kappaU_div_cell`, `kappaU_ratio_ge`: the constant: `κ_U ϖ⁻¹ = ∫χ²/((2π)^d sup χ²) · γ₀κ_U` (`tvsum_constant`) with
  `γ₀ = L^d sup χ²/∫χ²`, and `γ₀κ_U ≥ 1 - (2 + 2/√γ₀)(ε_U + ε_W) - 2√(η'/γ₀)` for `γ̃ = γ₀ + η'` (`gram_op_asymp` gives
  `‖G̃‖_op ≤ γ₀ + η'` with `η' → 0` as `ρ → ∞`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.R1

open MeasureTheory GaussianLean.Taper

section Env

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Envelope system** `(m, o)` for `g = c + g'` on `𝒦` (constant `C_*`), with `d = dim V`. -/
structure EnvSys (K : Set V) (g' m o : V → ℝ) (Cs : ℝ) : Prop where
  m_nonneg : ∀ ω, 0 ≤ m ω
  o_nonneg : ∀ ω, 0 ≤ o ω
  m_comp : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Cs⁻¹ * m k ≤ m ω ∧ m ω ≤ Cs * m k
  o_comp : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Cs⁻¹ * o k ≤ o ω ∧ o ω ≤ Cs * o k
  /-- (S1), first part -/
  s1a : ∀ ω : V, 1 ≤ ‖ω‖ → |g' ω| ≤ m ω
  /-- (S1), second part -/
  s1b : ∀ k ∈ K, ∀ ω : V, |g' ω - g' k| ≤ (1 + ‖ω - k‖) ^ ((Module.finrank ℝ V : ℝ) / 2) * m k
  /-- (S2) -/
  s2 : ∀ k ∈ K, ∀ ω : V, ‖ω - k‖ ≤ ‖k‖ / 2 → |g' ω - g' k| ≤ ‖ω - k‖ * o k

/-- `e_k(g) = |⟨(g - g(k))ũ_k, ũ_k⟩_{L²(f)}| = |∫ f (g - g(k)) |q_k|²| / ‖q_k‖²`, `q_k = 𝓕χ(· - k)`. -/
def ekC (f : V → ℝ) (χ : V → ℝ) (g : V → ℝ) (k : V) : ℝ :=
  |∫ ω, f ω * (g ω - g k) * ‖angFT (cplx χ) (ω - k)‖ ^ 2| / qnorm f (angFT (cplx χ)) k

/-- **Continuum analogue of `taper_four`**: for an envelope system, `e_k(c + g') ≤ R o(k) + C τ_R m(k)` for `k ∈ 𝒦`,
`0 ≤ R`, `2R ≤ |k|`; `τ_R = tauR (𝓕χ) a R` with `M_f + d/2 ≤ a` (e.g. `a = 2M_f + 2d`), and `C` depending only on
`C_f`, `M_f`, `a`, `χ`. -/
theorem tv_sum_ek {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : V → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf + (Module.finrank ℝ V : ℝ) / 2 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Set V) (c : ℝ) (g' m o : V → ℝ) (Cs : ℝ), EnvSys K g' m o Cs →
      ∀ k ∈ K, ∀ R : ℝ, 0 ≤ R → 2 * R ≤ ‖k‖ →
        ekC f χ (fun ω => c + g' ω) k ≤ R * o k + C * tauR (angFT (cplx χ)) a R * m k := by
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c0, hc0, hlow⟩ := qnorm_ge hf hχ.cplx hne'
  set G := angFT (cplx χ)
  have hG := hχ.cplx.rapidDecay
  have hc := hχ.cplx.continuous_angFT
  have hCf := hf.one_le_Cf
  set τ0 := tauR G a (-1)
  have hτ0 : 0 ≤ τ0 := tauR_nonneg _ _ _
  refine ⟨Cf * τ0 / c0, by positivity, fun K c g' m o Cs henv k hk R hR hRk => ?_⟩
  have hfk := hf.pos k
  have hq : 0 < qnorm f G k := lt_of_lt_of_le (by positivity) (hlow k)
  have hnear : ∀ ω, ‖ω - k‖ ≤ R → |g' ω - g' k| ≤ R * o k := by
    intro ω hω
    refine (henv.s2 k hk ω (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right hω (henv.o_nonneg k)
  have hmain := ek_le hf hG hc ha k hR (henv.o_nonneg k) (henv.m_nonneg k) hnear (henv.s1b k hk)
  have e : ∀ ω, (c + g' ω) - (c + g' k) = g' ω - g' k := fun ω => by ring
  unfold ekC
  simp only [e]
  rw [div_le_iff₀ hq]
  refine hmain.trans ?_
  have hτ := tauR_nonneg G a R
  have hm := henv.m_nonneg k
  have h1 : Cf * f k * m k * (τ0 * tauR G a R) ≤ Cf * τ0 / c0 * tauR G a R * m k * qnorm f G k := by
    have h2 : f k ≤ qnorm f G k / c0 := by rw [le_div_iff₀ hc0]; linarith [hlow k]
    have : Cf * τ0 / c0 * tauR G a R * m k * qnorm f G k = Cf * (qnorm f G k / c0) * m k * (τ0 * tauR G a R) := by
      ring
    rw [this]; gcongr
  nlinarith

/-- **`lem:tv-sum`(a)**: if `|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)` (`lem:tv-generic`(b), `sigma_sub_le`) and
`d_k(g) ≤ ε' m(k)` for `k ∈ 𝒦`, then `|σ_k(g) - g(k)| ≤ R o(k) + C τ_R m(k) + ε' m(k)` for `k ∈ 𝒦`, `0 ≤ R ≤ |k|/2`. -/
theorem tv_sum_a {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : V → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf + (Module.finrank ℝ V : ℝ) / 2 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Set V) (c : ℝ) (g' m o : V → ℝ) (Cs : ℝ), EnvSys K g' m o Cs →
      ∀ (σ dk : V → ℝ) (ε' : ℝ),
      (∀ k ∈ K, |σ k - (c + g' k)| ≤ ekC f χ (fun ω => c + g' ω) k + dk k) → (∀ k ∈ K, dk k ≤ ε' * m k) →
      ∀ k ∈ K, ∀ R : ℝ, 0 ≤ R → 2 * R ≤ ‖k‖ →
        |σ k - (c + g' k)| ≤ R * o k + C * tauR (angFT (cplx χ)) a R * m k + ε' * m k := by
  obtain ⟨C, hC, h⟩ := tv_sum_ek hf hχ hne ha
  refine ⟨C, hC, fun K c g' m o Cs henv σ dk ε' hσ hdk k hk R hR hRk => ?_⟩
  have := h K c g' m o Cs henv k hk R hR hRk
  linarith [hσ k hk, hdk k hk]

end Env

section D

open Matrix

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype K]

/-- **`lem:tv-sum`(d)**: under the hypotheses of `lem:tv-generic`(c) (`tv_generic_c_full`), with (b)
`ϖ ∑(σ_k(g) - g(k))² ≤ E_diag` and (c) `ϖ ∑ g(k)² ≥ I - E_lat` (`I = ∫_{ρ≤|ω|≤K} g²`):
`tr{Π(g⊕0)Π(g⊕0)} ≥ κ_U ϖ⁻¹ {(1-η)(I - E_lat) - η⁻¹ E_diag}` for `η ∈ (0,1]`. -/
theorem tv_sum_d (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp)
    (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hV : ∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k))
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 0 ≤ γt)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2)
    (hUt : ∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2)
    (gval : K → ℝ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (ϖ I Elat Ediag : ℝ) (hϖ : 0 < ϖ)
    (hb : ϖ * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2 ≤ Ediag)
    (hc : I - Elat ≤ ϖ * ∑ k, gval k ^ 2) :
    kappaU εW εU γt * ϖ⁻¹ * ((1 - η) * (I - Elat) - η⁻¹ * Ediag) ≤
      (Pi * Matrix.fromBlocks gp 0 0 0 * Pi * Matrix.fromBlocks gp 0 0 0).trace := by
  have h := tv_generic_c_full Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt gval
    η hη0
  have hκ : 0 ≤ kappaU εW εU γt := by unfold kappaU; positivity
  refine le_trans ?_ h
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ
  set A := ∑ k, gval k ^ 2
  set B := ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2
  have h1 : (1 - η) * (I - Elat) ≤ (1 - η) * (ϖ * A) := mul_le_mul_of_nonneg_left hc (by linarith)
  have h2 : η⁻¹ * (ϖ * B) ≤ η⁻¹ * Ediag := mul_le_mul_of_nonneg_left hb (by positivity)
  have e : ϖ⁻¹ * ((1 - η) * (ϖ * A) - η⁻¹ * (ϖ * B)) = (1 - η) * A - 1 / η * B := by
    field_simp
  rw [← e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end D

/-- `lem:tv-sum`(d), the constant: with `ϖ = (2π/L)^d`, `γ₀ = L^d S₂/I₂` (`S₂ = sup χ²`, `I₂ = ∫χ²`),
`κ_U ϖ⁻¹ = I₂/((2π)^d S₂) · (γ₀ κ_U)` (`tvsum_constant`). -/
theorem kappaU_div_cell {d : ℕ} {L I2 S2 : ℝ} (hL : 0 < L) (hI2 : 0 < I2) (hS2 : 0 < S2) (εW εU γt : ℝ) :
    kappaU εW εU γt * ((2 * Real.pi / L) ^ d)⁻¹ =
      I2 / ((2 * Real.pi) ^ d * S2) * (L ^ d * S2 / I2 * kappaU εW εU γt) := by
  rw [← GaussianLean.Taper.tvsum_constant (d := d) hL hI2 hS2]
  have : L ^ d * S2 / I2 ≠ 0 := by positivity
  field_simp

/-- `γ₀ κ_U ≥ 1 - (2 + 2/√γ₀)(ε_U + ε_W) - 2√η'/√γ₀` for `γ̃ = γ₀ + η'`, `0 ≤ ε_W ≤ 1`: the form
`κ_Uϖ⁻¹ ≥ ∫χ²/((2π)^d sup χ²) {1 - C(ε_U + ε_W) - o(1)}` of `lem:tv-sum`(d), `η' → 0` by `gram_op_asymp`. -/
theorem kappaU_ratio_ge {γ0 η' εU εW : ℝ} (hγ0 : 0 < γ0) (hη' : 0 ≤ η') (hU : 0 ≤ εU) (hW : 0 ≤ εW)
    (hW1 : εW ≤ 1) :
    1 - (2 + 2 / Real.sqrt γ0) * (εU + εW) - 2 * Real.sqrt η' / Real.sqrt γ0 ≤ γ0 * kappaU εW εU (γ0 + η') := by
  unfold kappaU
  set s := Real.sqrt γ0
  set t := Real.sqrt η'
  have hs : 0 < s := Real.sqrt_pos.2 hγ0
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hss : s * s = γ0 := Real.mul_self_sqrt hγ0.le
  have htt : t * t = η' := Real.mul_self_sqrt hη'
  have hsq : Real.sqrt (γ0 + η') ≤ s + t := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsq0 : s ≤ Real.sqrt (γ0 + η') := Real.sqrt_le_sqrt (by linarith)
  set e := εU + εW
  have he : 0 ≤ e := by positivity
  set D := Real.sqrt (γ0 + η') + εU + εW
  have hD : s ≤ D := by simp only [D]; linarith
  have hD' : D ≤ s + t + e := by simp only [D, e]; linarith
  have hDpos : 0 < D := lt_of_lt_of_le hs hD
  -- `B = γ₀/D² ∈ [1 - 2(t+e)/s, 1]`
  set B := γ0 * (D ^ 2)⁻¹
  have hB1 : B ≤ 1 := by
    simp only [B]; rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
  have hB0 : 1 - 2 * (t + e) / s ≤ B := by
    simp only [B]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← hss]
    have hx : 0 ≤ (D - s) := by linarith
    have h1 : (1 - 2 * (t + e) / s) ≤ 1 - 2 * (D - s) / s := by
      have : D - s ≤ t + e := by linarith
      have : 2 * (D - s) / s ≤ 2 * (t + e) / s := by gcongr
      linarith
    have h2 : (1 - 2 * (D - s) / s) * D ^ 2 ≤ s * s := by
      have e2 : (1 - 2 * (D - s) / s) * D ^ 2 = D ^ 2 - 2 * (D - s) * D ^ 2 / s := by field_simp
      rw [e2]
      have : (D - s) * D ^ 2 / s ≥ (D - s) * D := by
        rw [ge_iff_le, le_div_iff₀ hs]; nlinarith [mul_nonneg hx hDpos.le]
      have e3 : 2 * (D - s) * D ^ 2 / s = 2 * ((D - s) * D ^ 2 / s) := by ring
      rw [e3]
      nlinarith [sq_nonneg (D - s)]
    rcases le_or_gt 0 (1 - 2 * (t + e) / s) with hp | hp
    · nlinarith [sq_nonneg D]
    · nlinarith [sq_nonneg D, mul_nonneg hs.le hs.le]
  -- `A = (1+ε_W²)⁻² ∈ [1 - 2ε_W, 1]`
  set A := ((1 + εW ^ 2) ^ 2)⁻¹
  have hA1 : A ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg εW])
  have hA0 : 1 - 2 * εW ≤ A := by
    have hA : A = 1 / (1 + εW ^ 2) ^ 2 := by simp [A]
    rw [hA, le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ εW * (1 - εW) := mul_nonneg hW (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hW hW) h1, mul_nonneg (mul_nonneg hW hW) (mul_nonneg hW hW),
      mul_nonneg (mul_nonneg (mul_nonneg hW hW) (mul_nonneg hW hW)) hW, mul_nonneg hW hW,
      mul_nonneg (mul_nonneg hW hW) hW]
  have hAB : A + B - 1 ≤ A * B := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hB1)]
  have hgoal : γ0 * (A * (D ^ 2)⁻¹) = A * B := by simp only [B]; ring
  rw [hgoal]
  have e1 : 2 * (t + e) / s = 2 * t / s + 2 * e / s := by ring
  have e2 : (2 + 2 / s) * e = 2 * e + 2 * e / s := by ring
  have hWe : εW ≤ e := by simp only [e]; linarith
  rw [e2]
  linarith

end GaussianLean.R1
