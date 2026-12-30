import GaussianLean.Quadrature.QuadratureError

/-!
# `lem:quadleak` (II): the orders `h^d{min(1,h²|k|²) + h² + δ}` and `h^d{h²N² + h² + δ}`

`quadleakII_ek2_le` and `quadleakII_cross` (`GaussianLean.Quadrature.QuadratureError`) bound the quadrature error of
the stratified design with explicit constants on abstract cells (volume `vol`, diameter `≤ r`). Here the cells are
those of the paper: `vol = h^d` (any `vol`), `r = ρh` (`ρ = √d` for cubes) and `#cells · vol ≤ A` (`n = |D|h^{-d}`);
the bounds take the paper's form with constants depending only on `A, L, M, ρ, σ², G`:

* `quadII_ek_coeff_le`: `(Lρh + M min(2, |k|ρh))² ≤ 2L²ρ²h² + 8M² max(1,ρ²) min(1, h²|k|²)`;
* `quadleakII_ek2_order`: `e_k² ≤ vol · C_e {min(1, h²|k|²) + h² + δ}`;
* `quadleakII_cross_order`: `E|Σ c_k conj(X_k) E_k|² ≤ vol · C_η {h²N² + h² + δ} Σ|c_k|²v_k`.
-/

open MeasureTheory ProbabilityTheory Complex GaussianLean
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

/-- `(Lρh + M min(2, κρh))² ≤ 2L²ρ²h² + 8M² max(1,ρ²) min(1, h²κ²)`. -/
lemma quadII_ek_coeff_le {L M ρ h κ : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hκ : 0 ≤ κ) :
    (L * (ρ * h) + M * min 2 (κ * (ρ * h))) ^ 2 ≤
      2 * L ^ 2 * ρ ^ 2 * h ^ 2 + 8 * M ^ 2 * max 1 (ρ ^ 2) * min 1 (h ^ 2 * κ ^ 2) := by
  set t := κ * (ρ * h)
  have ht : 0 ≤ t := by positivity
  have hmin : min 2 t ^ 2 ≤ 4 * (max 1 (ρ ^ 2) * min 1 (h ^ 2 * κ ^ 2)) := by
    have hm0 : 0 ≤ min 2 t := le_min (by norm_num) ht
    have h1 : min 2 t ^ 2 ≤ 4 := by nlinarith [min_le_left 2 t]
    have h2 : min 2 t ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hm0 (min_le_right _ _) 2
    have hX : 0 ≤ h ^ 2 * κ ^ 2 := by positivity
    have hm1 : 1 ≤ max 1 (ρ ^ 2) := le_max_left _ _
    have hm2 : ρ ^ 2 ≤ max 1 (ρ ^ 2) := le_max_right _ _
    rcases le_total 1 (h ^ 2 * κ ^ 2) with hc | hc
    · rw [min_eq_left hc]; nlinarith
    · rw [min_eq_right hc]
      have : t ^ 2 = ρ ^ 2 * (h ^ 2 * κ ^ 2) := by simp only [t]; ring
      nlinarith [mul_le_mul_of_nonneg_right hm2 hX]
  have hsq : (L * (ρ * h) + M * min 2 t) ^ 2 ≤ 2 * (L * (ρ * h)) ^ 2 + 2 * (M * min 2 t) ^ 2 := by
    nlinarith [sq_nonneg (L * (ρ * h) - M * min 2 t)]
  have : (M * min 2 t) ^ 2 ≤ M ^ 2 * (4 * (max 1 (ρ ^ 2) * min 1 (h ^ 2 * κ ^ 2))) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
  nlinarith

section QuadleakIIOrders

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : E → (E → ℝ) → ℝ} (hY : IsContMod μ Y)
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {χ : E → ℝ} {J : Type*} [Fintype J]
  {cell : J → Set E} {U : J → Measure E} [∀ j, IsProbabilityMeasure (U j)] {vol L M : ℝ}

/-- The constant of `quadleakII_ek2_order`. -/
noncomputable def quadIIConstE (A L M ρ σ2 : ℝ) : ℝ :=
  A * max (4 * L ^ 2 * ρ ^ 2 * σ2) (max (16 * M ^ 2 * max 1 (ρ ^ 2) * σ2) (2 * M ^ 2))

/-- The constant of `quadleakII_cross_order`. -/
noncomputable def quadIIConstEta (A L M ρ σ2 G : ℝ) : ℝ :=
  A * (6 * G * max (M ^ 2 * σ2 * ρ ^ 2) (max (2 * L ^ 2 * ρ ^ 2 * σ2) (2 * M ^ 2)))

include hY in
lemma IsContMod.spectralCov_zero_nonneg : 0 ≤ spectralCov μ 0 := by
  rw [← hY.integral_sq 0]; exact integral_nonneg fun _ => sq_nonneg _

include hY in
/-- **`lem:quadleak` (II), order of `e_k²`**: on cells of volume `vol`, diameter `≤ ρh`, with `#cells · vol ≤ A`,
`e_k² ≤ vol · C_e {min(1, h²|k|²) + h² + δ}`, `C_e = quadIIConstE A L M ρ σ²` (`vol = h^d` in the paper). -/
theorem quadleakII_ek2_order {h ρ A δ : ℝ} (hD : DesignII ν χ cell U vol (ρ * h) L M) (hL : 0 ≤ L)
    (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hA : Fintype.card J * vol ≤ A) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x y : E, dist x y ≤ ρ * h → 2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ δ) (k : E) :
    ∫ ω, ∫ θ, ‖quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi U) ∂(gaussianField μ) ≤
      vol * quadIIConstE A L M ρ (spectralCov μ 0) * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ 2 + δ) := by
  refine (quadleakII_ek2_le hY hD hL hδ k).trans ?_
  set σ2 := spectralCov μ 0
  have hσ : 0 ≤ σ2 := hY.spectralCov_zero_nonneg
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hD.bdd 0)
  have hvol := hD.vol_pos
  have hc := quadII_ek_coeff_le (L := L) (M := M) (κ := ‖k‖) hρ hh (norm_nonneg k)
  set m := min 1 (h ^ 2 * ‖k‖ ^ 2)
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  set K := max (4 * L ^ 2 * ρ ^ 2 * σ2) (max (16 * M ^ 2 * max 1 (ρ ^ 2) * σ2) (2 * M ^ 2))
  have hK1 : 4 * L ^ 2 * ρ ^ 2 * σ2 ≤ K := le_max_left _ _
  have hK2 : 16 * M ^ 2 * max 1 (ρ ^ 2) * σ2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 2 * M ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  set B := 2 * (L * (ρ * h) + M * min 2 (‖k‖ * (ρ * h))) ^ 2 * σ2 + 2 * M ^ 2 * δ
  have hB : B ≤ K * (m + h ^ 2 + δ) := by
    have e1 : 2 * (L * (ρ * h) + M * min 2 (‖k‖ * (ρ * h))) ^ 2 * σ2 ≤
        2 * (2 * L ^ 2 * ρ ^ 2 * h ^ 2 + 8 * M ^ 2 * max 1 (ρ ^ 2) * m) * σ2 := by gcongr
    have e2 : 2 * (2 * L ^ 2 * ρ ^ 2 * h ^ 2 + 8 * M ^ 2 * max 1 (ρ ^ 2) * m) * σ2 =
        (4 * L ^ 2 * ρ ^ 2 * σ2) * h ^ 2 + (16 * M ^ 2 * max 1 (ρ ^ 2) * σ2) * m := by ring
    have e3 : (4 * L ^ 2 * ρ ^ 2 * σ2) * h ^ 2 ≤ K * h ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg h)
    have e4 : (16 * M ^ 2 * max 1 (ρ ^ 2) * σ2) * m ≤ K * m := mul_le_mul_of_nonneg_right hK2 hm0
    have e5 : 2 * M ^ 2 * δ ≤ K * δ := mul_le_mul_of_nonneg_right hK3 hδ0
    simp only [B]; nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  calc vol ^ 2 * (Fintype.card J : ℝ) * B = vol * ((Fintype.card J * vol) * B) := by ring
    _ ≤ vol * (A * (K * (m + h ^ 2 + δ))) := by gcongr
    _ = vol * quadIIConstE A L M ρ σ2 * (m + h ^ 2 + δ) := by simp only [quadIIConstE, K]; ring

include hY in
/-- **`lem:quadleak` (II), order of `η_N`**: with `‖Γ‖ ≤ G` (in the weighted form `hΓ`) and `|k| ≤ N` on `Ks`,
`E|Σ_k c_k conj(X_k)E_k|² ≤ vol · C_η {h²N² + h² + δ} Σ_k |c_k|²v_k`, `C_η = quadIIConstEta A L M ρ σ² G`. -/
theorem quadleakII_cross_order {h ρ A δ : ℝ} (hD : DesignII ν χ cell U vol (ρ * h) L M) (hL : 0 ≤ L)
    (hA : Fintype.card J * vol ≤ A) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x y : E, dist x y ≤ ρ * h → 2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ δ)
    (Ks : Finset E) (c : E → ℂ) {G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ w : E → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathX ν Y χ k ω)‖ ^ 2 ∂(gaussianField μ) ≤
      G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * coeffVar μ ν Y χ k) {N : ℝ} (hN : ∀ k ∈ Ks, ‖k‖ ≤ N) :
    ∫ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * (quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2
        ∂(Measure.pi U) ∂(gaussianField μ) ≤
      vol * quadIIConstEta A L M ρ (spectralCov μ 0) G * (h ^ 2 * N ^ 2 + h ^ 2 + δ) *
        ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k := by
  refine (quadleakII_cross hY hD hL hδ Ks c hG hΓ hN).trans ?_
  set σ2 := spectralCov μ 0
  have hσ : 0 ≤ σ2 := hY.spectralCov_zero_nonneg
  have hvol := hD.vol_pos
  set V := ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k
  have hV : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  set K := max (M ^ 2 * σ2 * ρ ^ 2) (max (2 * L ^ 2 * ρ ^ 2 * σ2) (2 * M ^ 2))
  have hK1 : M ^ 2 * σ2 * ρ ^ 2 ≤ K := le_max_left _ _
  have hK2 : 2 * L ^ 2 * ρ ^ 2 * σ2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 2 * M ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  set B := M ^ 2 * σ2 * (N * (ρ * h)) ^ 2 + 2 * L ^ 2 * (ρ * h) ^ 2 * σ2 + 2 * M ^ 2 * δ
  have hB : B ≤ K * (h ^ 2 * N ^ 2 + h ^ 2 + δ) := by
    have e1 : B = (M ^ 2 * σ2 * ρ ^ 2) * (h ^ 2 * N ^ 2) + (2 * L ^ 2 * ρ ^ 2 * σ2) * h ^ 2 +
        2 * M ^ 2 * δ := by simp only [B]; ring
    rw [e1]
    have e3 := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ h ^ 2 * N ^ 2)
    have e4 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg h)
    have e5 := mul_le_mul_of_nonneg_right hK3 hδ0
    nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hG6 : 0 ≤ 6 * G := by positivity
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  calc vol ^ 2 * (Fintype.card J : ℝ) * (6 * G * B) * V = vol * ((Fintype.card J * vol) * (6 * G * B) * V) := by
        ring
    _ ≤ vol * (A * (6 * G * (K * (h ^ 2 * N ^ 2 + h ^ 2 + δ))) * V) := by gcongr
    _ = vol * quadIIConstEta A L M ρ σ2 G * (h ^ 2 * N ^ 2 + h ^ 2 + δ) * V := by
        simp only [quadIIConstEta, K]; ring

end QuadleakIIOrders

end GaussianLean
