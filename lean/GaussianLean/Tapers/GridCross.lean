import GaussianLean.Tapers.GridTaperBounds
import GaussianLean.Tapers.SpectralCross
import GaussianLean.Tapers.GridSlowVariation
import GaussianLean.Tapers.LaurentSymbol

/-!
# Tapered exponentials on grids: cross inner products

* `integral_conj_chiHat_shift`: Parseval for the paper's `χ̂(ξ) = ∫χ e^{-i⟨ξ,x⟩}`:
  `∫ conj(χ̂(ζ)) χ̂(ζ + m) dζ = (2π)^d ĉ(m)`, `ĉ(m) = ∫χ² e^{-i⟨m,x⟩}`.
* `norm_Pkl_sub_le`: aliasing in the cross term: if `|\widehat{a^k} - χ̂(·-k)| ≤ E` and the same at `l` on `C_h`, and
  `|χ̂| ≤ B`, then `|⟨Φa^l,Φa^k⟩ - ∫_{C_h} F conj(χ̂(·-k)) χ̂(·-l)| ≤ E(2B+E) ∫_{C_h} F`.
* `mem_Ch_of_norm_sub_le`: `B̄(k, δπ/h) ⊂ C_h` for `k ∈ C_h^δ`.
* `card_le_of_abs_le`, `card_lat_le_of_norm_le`, `card_lat_le_of_mem_Ch`: counting points of `Λ = (2π/L)ℤ^d` in a ball and
  in `C_h`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper
open scoped Real
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Parseval for tapered exponentials, paper's convention**: `∫ conj(χ̂(ζ)) χ̂(ζ+m) dζ = (2π)^d ĉ(m)`. -/
theorem integral_conj_chiHat_shift {χ : E → ℝ} (hχ : IsTaper χ) (m : E) :
    ∫ ζ, (starRingEnd ℂ) (chiHat χ ζ) * chiHat χ (ζ + m) = ((2 * π) ^ d : ℝ) * chat χ m := by
  have h := integral_conj_q_mul_q hχ (0 : E) m
  rw [finrank_euclideanSpace_fin, sub_zero] at h
  rw [← h]
  simp only [chiHat]
  have := integral_neg_eq_self
    (fun ξ : E => (starRingEnd ℂ) (angFT (cplx χ) ξ) * angFT (cplx χ) (ξ - m)) volume
  simp only [sub_zero]
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [neg_add']

/-- `B̄(k, δπ/h) ⊂ C_h` for `k ∈ C_h^δ`. -/
lemma mem_Ch_of_norm_sub_le {h δ : ℝ} {ω k : E} (hk : k ∈ Chd h δ) (hω : ‖ω - k‖ ≤ δ * π / h) :
    ω ∈ Ch h := by
  by_contra hn
  have := dist_of_not_mem_Ch hn hk
  linarith

/-- **Aliasing in the cross term** on the grid. -/
theorem norm_Pkl_sub_le {F : E → ℝ} {Cf Mf : ℝ} (hF : DensityRatio F Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ)
    {h : ℝ} (hh : 0 < h) {k l : E} {Eb B : ℝ} (hB : ∀ ξ, ‖chiHat χ ξ‖ ≤ B)
    (hEk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb)
    (hEl : ∀ ω ∈ Ch h, ‖gridFT h χ l ω - chiHat χ (ω - l)‖ ≤ Eb) :
    ‖Pkl F h χ k l - ∫ ω in Ch h, ((F ω : ℝ) : ℂ) * ((starRingEnd ℂ) (chiHat χ (ω - k)) * chiHat χ (ω - l))‖ ≤
      Eb * (2 * B + Eb) * ∫ ω in Ch h, F ω := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hCh := measurableSet_Ch (d := d) h
  -- `Eb ≥ 0` unless `C_h` is empty (it is not: `0 ∈ C_h`)
  have h0 : (0 : E) ∈ Ch h := fun i => by simp; positivity
  have hEb : 0 ≤ Eb := (norm_nonneg _).trans (hEk 0 h0)
  have hIF := integrableOn_F hF (d := d) h
  have hck : Continuous (gridFT h χ k) := continuous_gridFT hχ hh k
  have hcl : Continuous (gridFT h χ l) := continuous_gridFT hχ hh l
  have hq := chiHat_continuous hχ
  have hqk : Continuous fun ω : E => chiHat χ (ω - k) := hq.comp (continuous_id.sub continuous_const)
  have hql : Continuous fun ω : E => chiHat χ (ω - l) := hq.comp (continuous_id.sub continuous_const)
  have hFm : Measurable fun ω => ((F ω : ℝ) : ℂ) := Complex.continuous_ofReal.measurable.comp hF.meas
  have hgk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω‖ ≤ B + Eb := fun ω hω => by
    have := norm_le_norm_add_norm_sub' (gridFT h χ k ω) (chiHat χ (ω - k))
    linarith [hEk ω hω, hB (ω - k)]
  have hgl : ∀ ω ∈ Ch h, ‖gridFT h χ l ω‖ ≤ B + Eb := fun ω hω => by
    have := norm_le_norm_add_norm_sub' (gridFT h χ l ω) (chiHat χ (ω - l))
    linarith [hEl ω hω, hB (ω - l)]
  -- integrability of both integrands on `C_h`
  have hI1 : IntegrableOn (fun ω => ((F ω : ℝ) : ℂ) * ((starRingEnd ℂ) (gridFT h χ k ω) * gridFT h χ l ω))
      (Ch h) := by
    refine (hIF.mul_const ((B + Eb) ^ 2)).mono' ?_ ?_
    · exact (hFm.aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp hck).mul hcl).aestronglyMeasurable)
    · refine (ae_restrict_iff' hCh).2 (Filter.Eventually.of_forall fun ω hω => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF.pos ω).le, RCLike.norm_conj, sq]
      have := hF.pos ω
      gcongr
      · exact hgk ω hω
      · exact hgl ω hω
  have hI2 : IntegrableOn (fun ω => ((F ω : ℝ) : ℂ) * ((starRingEnd ℂ) (chiHat χ (ω - k)) * chiHat χ (ω - l)))
      (Ch h) := by
    refine (hIF.mul_const (B ^ 2)).mono' ?_ ?_
    · exact (hFm.aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp hqk).mul hql).aestronglyMeasurable)
    · refine (ae_restrict_iff' hCh).2 (Filter.Eventually.of_forall fun ω _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF.pos ω).le, RCLike.norm_conj, sq]
      have := hF.pos ω
      gcongr
      · exact hB _
      · exact hB _
  unfold Pkl
  rw [← integral_sub hI1 hI2, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (hI1.sub hI2).norm (hIF.const_mul _) hCh fun ω hω => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF.pos ω).le]
  have hFω := (hF.pos ω).le
  set a := gridFT h χ k ω
  set b := gridFT h χ l ω
  set p := chiHat χ (ω - k)
  set q := chiHat χ (ω - l)
  have e : (starRingEnd ℂ) a * b - (starRingEnd ℂ) p * q = (starRingEnd ℂ) (a - p) * b + (starRingEnd ℂ) p * (b - q) := by
    simp only [map_sub]; ring
  have hn : ‖(starRingEnd ℂ) a * b - (starRingEnd ℂ) p * q‖ ≤ Eb * (2 * B + Eb) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have h1 : ‖a - p‖ * ‖b‖ ≤ Eb * (B + Eb) := mul_le_mul (hEk ω hω) (hgl ω hω) (norm_nonneg _) hEb
    have h2 : ‖p‖ * ‖b - q‖ ≤ B * Eb := mul_le_mul (hB _) (hEl ω hω) (norm_nonneg _) hB0
    nlinarith
  calc F ω * ‖(starRingEnd ℂ) a * b - (starRingEnd ℂ) p * q‖ ≤ F ω * (Eb * (2 * B + Eb)) := by gcongr
    _ = Eb * (2 * B + Eb) * F ω := by ring

/-! ### Counting lattice points -/

/-- A finite set of integer vectors with `|m_i| ≤ X` has at most `(2X+1)^d` elements. -/
lemma card_le_of_abs_le {T : Finset (Fin d → ℤ)} {X : ℝ} (hX : 0 ≤ X)
    (hT : ∀ m ∈ T, ∀ i, |((m i : ℤ) : ℝ)| ≤ X) : (T.card : ℝ) ≤ (2 * X + 1) ^ d := by
  set N := ⌊X⌋₊
  have hsub : T ⊆ box d N := by
    intro m hm
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : |m i| ≤ ⌊X⌋ := Int.le_floor.2 (by push_cast; exact hT m hm i)
    rw [← Int.natCast_floor_eq_floor hX] at h1
    exact abs_le.mp h1
  have hc : (T.card : ℝ) ≤ ((box d N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  rw [card_box] at hc
  push_cast at hc
  refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have := Nat.floor_le hX
  linarith

/-- Lattice points of `Λ = (2π/L)ℤ^d` in a ball of radius `r`: at most `(rL/π + 1)^d`. -/
lemma card_lat_le_of_norm_le {L r : ℝ} (hL : 0 < L) (hr : 0 ≤ r) {T : Finset (Fin d → ℤ)}
    (hT : ∀ m ∈ T, ‖lat L m‖ ≤ r) : (T.card : ℝ) ≤ (r * L / π + 1) ^ d := by
  have h := card_le_of_abs_le (T := T) (X := r * L / (2 * π)) (by positivity) fun m hm i => by
    have h1 : |(lat L m) i| ≤ r := (abs_apply_le_norm (lat L m) i).trans (hT m hm)
    have e : (lat L m) i = 2 * π / L * (m i : ℝ) := rfl
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / L)] at h1
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hL] at h1
    nlinarith [abs_nonneg ((m i : ℤ) : ℝ)]
  refine h.trans (le_of_eq ?_)
  congr 1; field_simp

/-- Lattice points of `Λ` in `C_h`: at most `(L/h + 1)^d`. -/
lemma card_lat_le_of_mem_Ch {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {T : Finset (Fin d → ℤ)}
    (hT : ∀ m ∈ T, lat L m ∈ Ch h) : (T.card : ℝ) ≤ (L / h + 1) ^ d := by
  have h := card_le_of_abs_le (T := T) (X := L / (2 * h)) (by positivity) fun m hm i => by
    have h1 : |(lat L m) i| ≤ π / h := hT m hm i
    have e : (lat L m) i = 2 * π / L * (m i : ℝ) := rfl
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / L)] at h1
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hL hh] at h1
    nlinarith [abs_nonneg ((m i : ℤ) : ℝ), Real.pi_pos]
  refine h.trans (le_of_eq ?_)
  congr 1; field_simp

end GaussianLean.TaperGrid
