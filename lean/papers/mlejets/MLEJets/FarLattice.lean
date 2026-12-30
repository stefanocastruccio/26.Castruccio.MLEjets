import Mathlib
import GaussianLean.Lattice.RiemannSums


/-!
# Riemann sums for the band condition (`lem:far-lattice`)

* `far_lattice`: **`lem:far-lattice`** from the Riemann-sum bound and three geometric facts that enter as hypotheses
  (class 2): the cells of `s ℤ^d ∩ B ∩ H` cover `B ∩ H` up to measure `C_b s K^{d-1}` (`HypLatticeCover`, the
  `√d s`-neighbourhood of `∂B ∪ ∂H`), `∫_{B∩H} = ½ ∫_B` for even integrands (`H ∩ -H = ∅` and `ℝ^d \ (H ∪ -H)` is
  null), and the counting bounds `m = 2#𝒦 ∈ [c s^{-d}K^d, C s^{-d}K^d]`. The constants are explicit.
-/


namespace GaussianLean

open MeasureTheory Real Finset

/-- **The algebra of `lem:far-lattice`**: if `s^d ∑_k φ(k) ≥ ½I - C_b s K^{d-1} - 2√d G s · s^d #𝒦` (`I = ∫_B φ`),
`m = 2#𝒦` with `c s^{-d}K^d ≤ m ≤ C s^{-d}K^d`, then
`∑_k φ(k) ≥ (1/(2C)) m {K^{-d} I - C'(s/K + G s)}` with `C' = max(2C C_b/c, 2C√d)`. -/
theorem far_lattice_algebra {sumφ I m s K G Cb c C dd : ℝ} (hs : 0 < s) (hK : 0 < K) (hG : 0 ≤ G)
    (hc : 0 < c) (hC : 0 < C) (hCb : 0 ≤ Cb) (hI : 0 ≤ I) (hm0 : 0 ≤ m)
    {sd Kd : ℝ} (hsd : 0 < sd) (hKd : 0 < Kd)
    (hmlo : c * Kd / sd ≤ m) (hmhi : m ≤ C * Kd / sd)
    (hsum : sd * sumφ ≥ I / 2 - Cb * s * (Kd / K) - 2 * Real.sqrt dd * G * s * sd * (m / 2)) :
    sumφ ≥ 1 / (2 * C) * m * (I / Kd - max (2 * C * Cb / c) (2 * C * Real.sqrt dd) * (s / K + G * s)) := by
  set C' := max (2 * C * Cb / c) (2 * C * Real.sqrt dd)
  have hC'1 : 2 * C * Cb / c ≤ C' := le_max_left _ _
  have hC'2 : 2 * C * Real.sqrt dd ≤ C' := le_max_right _ _
  have hsq := Real.sqrt_nonneg dd
  -- divide `hsum` by `sd`
  have h1 : sumφ ≥ I / (2 * sd) - Cb * s * (Kd / K) / sd - Real.sqrt dd * G * s * m := by
    have : sd * sumφ ≥ sd * (I / (2 * sd) - Cb * s * (Kd / K) / sd - Real.sqrt dd * G * s * m) := by
      have e : sd * (I / (2 * sd) - Cb * s * (Kd / K) / sd - Real.sqrt dd * G * s * m) =
          I / 2 - Cb * s * (Kd / K) - 2 * Real.sqrt dd * G * s * sd * (m / 2) := by field_simp
      rw [e]; exact hsum
    exact le_of_mul_le_mul_left this hsd
  -- `I/(2 sd) ≥ (1/(2C)) m I/Kd`
  have h2 : 1 / (2 * C) * m * (I / Kd) ≤ I / (2 * sd) := by
    have : m / Kd ≤ C / sd := by
      rw [div_le_div_iff₀ hKd hsd]; rw [le_div_iff₀ hsd] at hmhi; linarith
    calc 1 / (2 * C) * m * (I / Kd) = I / (2 * C) * (m / Kd) := by ring
      _ ≤ I / (2 * C) * (C / sd) := by gcongr
      _ = I / (2 * sd) := by field_simp
  -- `Cb s Kd/(K sd) ≤ (1/(2C)) m C' s/K`
  have h3 : Cb * s * (Kd / K) / sd ≤ 1 / (2 * C) * m * (C' * (s / K)) := by
    have hm' : Kd / sd ≤ m / c := by rw [le_div_iff₀ hc]; rw [mul_div_assoc] at hmlo; linarith
    calc Cb * s * (Kd / K) / sd = Cb * (s / K) * (Kd / sd) := by ring
      _ ≤ Cb * (s / K) * (m / c) := by gcongr
      _ = 1 / (2 * C) * m * (2 * C * Cb / c * (s / K)) := by field_simp
      _ ≤ 1 / (2 * C) * m * (C' * (s / K)) := by gcongr
  have h4 : Real.sqrt dd * G * s * m ≤ 1 / (2 * C) * m * (C' * (G * s)) := by
    calc Real.sqrt dd * G * s * m = 1 / (2 * C) * m * (2 * C * Real.sqrt dd * (G * s)) := by field_simp
      _ ≤ 1 / (2 * C) * m * (C' * (G * s)) := by gcongr
  have e : 1 / (2 * C) * m * (I / Kd - C' * (s / K + G * s)) =
      1 / (2 * C) * m * (I / Kd) - 1 / (2 * C) * m * (C' * (s / K)) - 1 / (2 * C) * m * (C' * (G * s)) := by ring
  rw [e]; linarith

/-- **Named geometric hypothesis of `lem:far-lattice`**: the cells `k + [-s/2,s/2)^d`, `k ∈ 𝒦 = sℤ^d ∩ B ∩ H`, cover
`B ∩ H` up to a set of measure `≤ C_b s K^{d-1}` (the `√d s`-neighbourhood of `∂B ∪ ∂H`). *Assumed*: elementary
geometry of the band and the half-space, not formalized. -/
def HypLatticeCover {E ι : Type*} [MeasurableSpace E] (μ : Measure E) (K : Finset ι) (Q : ι → Set E)
    (BH R : Set E) (bound : ℝ) : Prop :=
  MeasurableSet R ∧ BH ⊆ (⋃ k ∈ K, Q k) ∪ R ∧ μ.real R ≤ bound ∧ μ R < ⊤

/-- **`lem:far-lattice`** (class 2 relative to `HypLatticeCover`, the half-space identity `hhalf` and the counting
bounds `hmlo`, `hmhi`): `∑_{k∈𝒦} min{x(k)²,1} ≥ c' m {K^{-d}∫_B min{x²,1} - C'(s/K + Gs)}` with `c' = 1/(2C)` and
`C' = max(2C C_b/c, 2C√d)`. The cells are cubes of side `s` (measure `s^d`, every point within `√d s/2` of the
center in the Euclidean norm), convex, on which `x` is differentiable with `|∇x| ≤ G`. -/
theorem far_lattice {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (K : Finset ι) (Q : ι → Set E) (ctr : ι → E)
    (hQm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) (hQc : ∀ k ∈ K, Convex ℝ (Q k))
    {s Kb G Cb c C dd : ℝ} (hs : 0 < s) (hKb : 0 < Kb) (hG0 : 0 ≤ G) (hc : 0 < c) (hC : 0 < C) (hCb : 0 ≤ Cb)
    (hv : ∀ k ∈ K, μ.real (Q k) = s ^ dd) (hfin : ∀ k ∈ K, μ (Q k) < ⊤)
    (hctr : ∀ k ∈ K, ctr k ∈ Q k) (hdiam : ∀ k ∈ K, ∀ ω ∈ Q k, ‖ω - ctr k‖ ≤ Real.sqrt dd * s / 2)
    {x : E → ℝ} (hxm : Measurable x) {x' : E → E →L[ℝ] ℝ}
    (hx : ∀ k ∈ K, ∀ ω ∈ Q k, HasFDerivWithinAt x (x' ω) (Q k) ω) (hG : ∀ k ∈ K, ∀ ω ∈ Q k, ‖x' ω‖ ≤ G)
    {Bd BH R : Set E}
    (hcover : HypLatticeCover μ K Q BH R (Cb * s * (Kb ^ dd / Kb)))
    (hhalf : ∫ ω in BH, min (x ω ^ 2) 1 ∂μ = (1 / 2) * ∫ ω in Bd, min (x ω ^ 2) 1 ∂μ)
    (hmlo : c * Kb ^ dd / s ^ dd ≤ 2 * K.card) (hmhi : (2 * K.card : ℝ) ≤ C * Kb ^ dd / s ^ dd) :
    ∑ k ∈ K, min (x (ctr k) ^ 2) 1 ≥ 1 / (2 * C) * (2 * K.card) *
      ((∫ ω in Bd, min (x ω ^ 2) 1 ∂μ) / Kb ^ dd -
        max (2 * C * Cb / c) (2 * C * Real.sqrt dd) * (s / Kb + G * s)) := by
  obtain ⟨hRm, hcov, hR, hRfin⟩ := hcover
  set φ : E → ℝ := fun ω => min (x ω ^ 2) 1
  have hφm : Measurable φ := (hxm.pow_const 2).min measurable_const
  have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => le_min (sq_nonneg _) zero_le_one
  have hφ1 : ∀ ω, φ ω ≤ 1 := fun ω => min_le_right _ _
  have hε : ∀ k ∈ K, ∀ ω ∈ Q k, φ ω ≤ φ (ctr k) + 2 * (G * (Real.sqrt dd * s / 2)) := by
    intro k hk ω hω
    have := riemann_cell_bound (hQc k hk) (hx k hk) (hG k hk) (hctr k hk) (hdiam k hk) hω
    rw [abs_le] at this; simp only [φ]; linarith
  have hR' := riemann_sum_lower μ K Q hQm hdisj hv hfin hRm hcov hR hRfin hφm hφ0 hφ1 ctr hε
  rw [hhalf] at hR'
  have hI0 : 0 ≤ ∫ ω in Bd, φ ω ∂μ := integral_nonneg fun ω => hφ0 ω
  have hsd : 0 < s ^ dd := rpow_pos_of_pos hs dd
  have hKd : 0 < Kb ^ dd := rpow_pos_of_pos hKb dd
  refine far_lattice_algebra hs hKb hG0 hc hC hCb hI0 (by positivity) hsd hKd hmlo hmhi ?_
  have e : s ^ dd * (2 * (G * (Real.sqrt dd * s / 2))) * K.card ≤
      2 * Real.sqrt dd * G * s * s ^ dd * ((2 * K.card) / 2) := by
    have : 0 ≤ s ^ dd * G * Real.sqrt dd * s * K.card := by positivity
    nlinarith
  simp only [φ] at hR' e ⊢
  linarith

end GaussianLean
