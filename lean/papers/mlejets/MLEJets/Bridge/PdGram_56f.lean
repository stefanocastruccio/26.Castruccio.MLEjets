import GaussianLean.Tapers.GramUniform
import GaussianLean.Tapers.SpectralAsymp
import GaussianLean.Tapers.WeightedL2

/-!
# `lem:pd-gram`, the Gram matrix of several tapers with disjoint supports

Paper: `supp/part2.tex`, Lemma `lem:pd-gram`.

* `cross_56f`: `Q(k,l) = ∫ f conj(𝓕χ(·-k)) 𝓕χ'(·-l)`; `cross_unif_56f`: for `χχ' = 0`, `|Q(k,l)| ≤ η(f(k)f(l))^{1/2}(1+|k-l|)^{-(d+1)}`
  for all `l` and all `|k| ≥ ρ(η)`.
* **`lem_pd_gram_56f`**: for tapers `χ_i` with `χ_iχ_j = 0` (`i ≠ j`), each supported in a cube of side `L`, `|χ_i| ≤ B`,
  `L^dB²/∫χ_i² ≤ Γ`: the Gram matrix of the normalised `q_{ik}`, `k ∈ 𝒦 ⊂ (2π/L)ℤ^d ∩ {|k| ≥ ρ}`, has norm `≤ Γ + η`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Complex Set Filter GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.WeightedL2
open scoped Real InnerProductSpace

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Q(k,l) = ∫ f conj(𝓕χ(·-k)) 𝓕χ'(·-l)`. -/
def cross_56f (f χ χ' : E → ℝ) (k l : E) : ℂ :=
  ∫ ω, ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (angFT (cplx χ) (ω - k)) * angFT (cplx χ') (ω - l))

/-- `∫ conj(𝓕χ(·-k)) 𝓕χ'(·-l) = 0` for disjoint tapers. -/
lemma cross_flat_56f {χ χ' : E → ℝ} (hχ : IsTaper χ) (hχ' : IsTaper χ') (hdis : ∀ x, χ x * χ' x = 0) (k l : E) :
    ∫ ω, (starRingEnd ℂ) (angFT (cplx χ) (ω - k)) * angFT (cplx χ') (ω - l) = 0 := by
  have h := angFT_plancherel (hχ.cplx.modul k).toSchwartz (hχ'.cplx.modul l).toSchwartz
  simp only [IsCTaper.coe_toSchwartz, angFT_modul] at h
  rw [h]
  have h0 : ∀ x : E, (starRingEnd ℂ) (Taper.modul k (cplx χ) x) * Taper.modul l (cplx χ') x = 0 := fun x => by
    simp only [Taper.modul, cplx, map_mul, Complex.conj_ofReal]
    have : ((χ x : ℝ) : ℂ) * ((χ' x : ℝ) : ℂ) = 0 := by rw [← Complex.ofReal_mul, hdis, Complex.ofReal_zero]
    calc _ = (starRingEnd ℂ) (Complex.exp (-(((⟪x, k⟫_ℝ : ℝ) : ℂ) * I))) * Complex.exp (-(((⟪x, l⟫_ℝ : ℝ) : ℂ) * I)) *
          (((χ x : ℝ) : ℂ) * ((χ' x : ℝ) : ℂ)) := by ring
      _ = 0 := by rw [this, mul_zero]
  simp only [h0, integral_zero, mul_zero]

lemma norm_angFT_int_56f {χ : E → ℝ} (hχ : IsTaper χ) (A : ℝ) :
    Integrable fun ζ : E => (1 + ‖ζ‖) ^ A * ‖angFT (cplx χ) ζ‖ := by
  obtain ⟨C, hC, h⟩ := hχ.cplx.decay (A + (d + 1))
  have hfr : (Module.finrank ℝ E : ℝ) < d + 1 := by rw [finrank_euclideanSpace_fin]; linarith
  refine ((integrable_one_add_norm (μ := (volume : Measure E)) hfr).const_mul C).mono' ?_ (Eventually.of_forall fun ζ => ?_)
  · have hc := hχ.cplx.continuous_angFT
    exact (((continuous_const.add continuous_norm).rpow_const fun ζ => Or.inl
      (by positivity : (0 : ℝ) < 1 + ‖ζ‖).ne').mul hc.norm).aestronglyMeasurable
  · have hw : 0 < 1 + ‖ζ‖ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 + ‖ζ‖) ^ A * ‖angFT (cplx χ) ζ‖ ≤ (1 + ‖ζ‖) ^ A * (C * (1 + ‖ζ‖) ^ (-(A + (d + 1)))) :=
          mul_le_mul_of_nonneg_left (h ζ) (by positivity)
      _ = C * ((1 + ‖ζ‖) ^ A * (1 + ‖ζ‖) ^ (-(A + (d + 1)))) := by ring
      _ = C * (1 + ‖ζ‖) ^ (-(d + 1 : ℝ)) := by rw [← Real.rpow_add hw]; congr 2; ring

lemma ratio_geom_56f {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (k l : E) :
    f k ≤ Real.sqrt Cf * (1 + ‖k - l‖) ^ (Mf / 2) * Real.sqrt (f k * f l) := by
  have hw : 0 < 1 + ‖k - l‖ := by positivity
  have hCf : 0 ≤ Cf := by linarith [hf.one_le_Cf]
  have h1 := hf.ratio k l
  have h2 := (hf.pos k).le
  have h3 := (hf.pos l).le
  have e : Real.sqrt Cf * (1 + ‖k - l‖) ^ (Mf / 2) * Real.sqrt (f k * f l) =
      Real.sqrt (Cf * (1 + ‖k - l‖) ^ Mf * (f k * f l)) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ Cf * (1 + ‖k - l‖) ^ Mf), Real.sqrt_mul hCf]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le]; congr 1; ring
  rw [e]
  refine Real.le_sqrt_of_sq_le ?_
  calc f k ^ 2 = f k * f k := sq _
    _ ≤ f k * (Cf * (1 + ‖k - l‖) ^ Mf * f l) := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- **The cross terms are small and decay**, uniformly in `l`. -/
theorem cross_unif_56f {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hii : SlowVar f) {χ χ' : E → ℝ}
    (hχ : IsTaper χ) (hχ' : IsTaper χ') (hdis : ∀ x, χ x * χ' x = 0) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ k l : E, ρ ≤ ‖k‖ →
      ‖cross_56f f χ χ' k l‖ ≤ η * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-(d + 1 : ℝ)) := by
  intro η hη
  set G := angFT (cplx χ)
  set G' := angFT (cplx χ')
  have hGc : Continuous G := hχ.cplx.continuous_angFT
  have hGc' : Continuous G' := hχ'.cplx.continuous_angFT
  have hCf1 := hf.one_le_Cf
  have hMf := hf.Mf_nonneg
  set M : ℝ := 2 * (d + 1) + Mf / 2 + Mf / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  -- decay
  obtain ⟨C1, hC1, h1⟩ := hχ'.cplx.decay M
  obtain ⟨C0, hC0, h0⟩ := hχ'.cplx.decay 0
  have hG'b : ∀ ζ, ‖G' ζ‖ ≤ C0 := fun ζ => by simpa using h0 ζ
  set A1 := ∫ ζ : E, (1 + ‖ζ‖) ^ (Mf + M) * ‖G ζ‖
  have hA1 : 0 ≤ A1 := integral_nonneg fun ζ => by positivity
  have hdecay : ∀ k l, ‖cross_56f f χ χ' k l‖ ≤ f k * (Cf * C1 * A1) * (1 + ‖k - l‖) ^ (-M) := by
    intro k l
    have hi := ((norm_angFT_int_56f hχ (Mf + M)).comp_sub_right k).const_mul (f k * Cf * C1 * (1 + ‖k - l‖) ^ (-M))
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hf.pos ω).le]
      have hw : 0 < 1 + ‖ω - k‖ := by positivity
      have hw' : 0 < 1 + ‖ω - l‖ := by positivity
      have hkl : 0 < 1 + ‖k - l‖ := by positivity
      have hp : 1 + ‖k - l‖ ≤ (1 + ‖ω - k‖) * (1 + ‖ω - l‖) := by
        have : ‖k - l‖ ≤ ‖ω - k‖ + ‖ω - l‖ := by
          calc ‖k - l‖ = ‖(ω - l) - (ω - k)‖ := by congr 1; abel
            _ ≤ ‖ω - l‖ + ‖ω - k‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        nlinarith [norm_nonneg (ω - k), norm_nonneg (ω - l)]
      have h2 : (1 + ‖ω - l‖) ^ (-M) ≤ (1 + ‖ω - k‖) ^ M * (1 + ‖k - l‖) ^ (-M) := by
        rw [Real.rpow_neg hw'.le, Real.rpow_neg hkl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          ← Real.mul_rpow hw'.le hw.le]
        exact Real.rpow_le_rpow hkl.le (by linarith [mul_comm (1 + ‖ω - k‖) (1 + ‖ω - l‖)]) hM0
      calc f ω * (‖G (ω - k)‖ * ‖G' (ω - l)‖) ≤
            (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * (‖G (ω - k)‖ * (C1 * ((1 + ‖ω - k‖) ^ M * (1 + ‖k - l‖) ^ (-M)))) := by
            have := (hf.pos k).le
            exact mul_le_mul (hf.ratio ω k) (mul_le_mul_of_nonneg_left ((h1 _).trans (mul_le_mul_of_nonneg_left h2 hC1))
              (norm_nonneg _)) (by positivity) (by positivity)
        _ = f k * Cf * C1 * (1 + ‖k - l‖) ^ (-M) * ((1 + ‖ω - k‖) ^ (Mf + M) * ‖G (ω - k)‖) := by
            rw [Real.rpow_add hw Mf M]; ring
    · rw [integral_const_mul, integral_sub_right_eq_self (fun ζ : E => (1 + ‖ζ‖) ^ (Mf + M) * ‖G ζ‖) k]
      ring
  -- smallness, uniform in `l`
  set h : E → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ with hh
  have hhi : Integrable h := norm_angFT_int_56f hχ Mf
  have hh0 : ∀ ζ, 0 ≤ h ζ := fun ζ => by positivity
  have hsmall : ∀ δ > 0, ∃ ρ : ℝ, ∀ k l, ρ ≤ ‖k‖ → ‖cross_56f f χ χ' k l‖ ≤ δ * f k := by
    intro δ hδ
    set I := ∫ ζ, h ζ
    have hI : 0 ≤ I := integral_nonneg hh0
    -- the tail
    have htail : Tendsto (fun n : ℕ => ∫ ζ in (Metric.closedBall (0 : E) n)ᶜ, h ζ) atTop (nhds 0) := by
      have h3 := tendsto_setIntegral_of_antitone (μ := volume) (f := h) (s := fun n : ℕ => (Metric.closedBall (0 : E) n)ᶜ)
        (fun n => Metric.isClosed_closedBall.measurableSet.compl)
        (fun m n hmn => compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)))
        ⟨0, hhi.integrableOn⟩
      have h4 : ⋂ n : ℕ, (Metric.closedBall (0 : E) n)ᶜ = ∅ := by
        rw [← Set.compl_iUnion, Metric.iUnion_closedBall_nat, Set.compl_univ]
      rwa [h4, Measure.restrict_empty, integral_zero_measure] at h3
    obtain ⟨R, hR⟩ := (htail.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * (C0 + 1) * (Cf + 1))))).exists
    obtain ⟨ρ, hρ⟩ := SlowVar.local hf.pos hii R (Nat.cast_nonneg R) (δ / (2 * (C0 + 1) * (I + 1))) (by positivity)
    refine ⟨ρ, fun k l hk => ?_⟩
    have hfk := hf.pos k
    -- subtract the flat integral
    have hii' : Integrable fun ω => (starRingEnd ℂ) (G (ω - k)) * G' (ω - l) := by
      have h5 := (norm_angFT_int_56f hχ 0).comp_sub_right k
      simp only [Real.rpow_zero, one_mul] at h5
      refine (h5.const_mul C0).mono' (((Complex.continuous_conj.comp (hGc.comp (continuous_id.sub continuous_const))).mul
        (hGc'.comp (continuous_id.sub continuous_const))).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG'b _) (norm_nonneg _)
    have hfi' : Integrable fun ω => ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G' (ω - l)) := by
      refine ((hhi.comp_sub_right k).const_mul (Cf * f k * C0)).mono' ((Complex.measurable_ofReal.comp hf.meas).aestronglyMeasurable.mul
        hii'.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hf.pos ω).le]
      calc f ω * (‖G (ω - k)‖ * ‖G' (ω - l)‖) ≤ (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * (‖G (ω - k)‖ * C0) :=
            mul_le_mul (hf.ratio ω k) (mul_le_mul_of_nonneg_left (hG'b _) (norm_nonneg _)) (by positivity) (by positivity)
        _ = _ := by simp only [h]; ring
    have e : cross_56f f χ χ' k l = ∫ ω, (((f ω - f k : ℝ)) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G' (ω - l)) := by
      have h6 : ∫ ω, ((f k : ℝ) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G' (ω - l)) = 0 := by
        rw [integral_const_mul, cross_flat_56f hχ hχ' hdis, mul_zero]
      rw [← sub_zero (cross_56f f χ χ' k l), ← h6]
      unfold cross_56f
      rw [← integral_sub hfi' (hii'.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; push_cast; ring
    rw [e]
    set B := (Metric.closedBall (0 : E) R)ᶜ
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet.compl
    have hmaj : Integrable fun ζ => f k * C0 * (δ / (2 * (C0 + 1) * (I + 1)) * h ζ + (Cf + 1) * B.indicator h ζ) :=
      ((hhi.const_mul _).add ((hhi.indicator hBm).const_mul _)).const_mul _
    refine (norm_integral_le_of_norm_le (hmaj.comp_sub_right k) (Eventually.of_forall fun ω => ?_)).trans ?_
    · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      set ζ := ω - k with hζ
      have hw1 : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow (by linarith [norm_nonneg ζ]) hMf
      have hGh : ‖G ζ‖ ≤ h ζ := by simp only [h]; exact le_mul_of_one_le_left (norm_nonneg _) hw1
      have hGG : ‖G ζ‖ * ‖G' (ω - l)‖ ≤ ‖G ζ‖ * C0 := mul_le_mul_of_nonneg_left (hG'b _) (norm_nonneg _)
      by_cases hζR : ζ ∈ B
      · rw [Set.indicator_of_mem hζR]
        have h7 : |f ω - f k| ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
          have h8 := hf.ratio ω k
          have h9 := (hf.pos ω).le
          rw [abs_le]; constructor <;> nlinarith
        calc |f ω - f k| * (‖G ζ‖ * ‖G' (ω - l)‖) ≤ ((Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k) * (‖G ζ‖ * C0) :=
              mul_le_mul h7 hGG (by positivity) (by positivity)
          _ = f k * C0 * ((Cf + 1) * h ζ) := by simp only [h]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (by positivity) (hh0 ζ))) (by positivity)
      · rw [Set.indicator_of_notMem hζR, mul_zero, add_zero]
        have hζR' : ‖ζ‖ ≤ R := by simpa [B] using hζR
        have h7 := hρ k hk ζ hζR'
        rw [show ζ + k = ω by rw [hζ]; abel] at h7
        calc |f ω - f k| * (‖G ζ‖ * ‖G' (ω - l)‖) ≤ (δ / (2 * (C0 + 1) * (I + 1)) * f k) * (h ζ * C0) :=
              mul_le_mul h7 (hGG.trans (mul_le_mul_of_nonneg_right hGh hC0)) (by positivity) (by positivity)
          _ = _ := by ring
    · rw [integral_sub_right_eq_self (fun ζ => f k * C0 * (δ / (2 * (C0 + 1) * (I + 1)) * h ζ + (Cf + 1) * B.indicator h ζ)) k,
        integral_const_mul, integral_add (hhi.const_mul _) ((hhi.indicator hBm).const_mul _), integral_const_mul,
        integral_const_mul, integral_indicator hBm]
      have a1 : C0 * (δ / (2 * (C0 + 1) * (I + 1)) * I) ≤ δ / 2 := by
        calc C0 * (δ / (2 * (C0 + 1) * (I + 1)) * I) = δ / 2 * (C0 / (C0 + 1)) * (I / (I + 1)) := by field_simp
          _ ≤ δ / 2 * 1 * 1 := by
              gcongr
              · exact (div_le_one (by positivity)).2 (by linarith)
              · exact (div_le_one (by positivity)).2 (by linarith)
          _ = δ / 2 := by ring
      have a2 : C0 * ((Cf + 1) * ∫ ζ in B, h ζ) ≤ δ / 2 := by
        calc C0 * ((Cf + 1) * ∫ ζ in B, h ζ) ≤ C0 * ((Cf + 1) * (δ / (2 * (C0 + 1) * (Cf + 1)))) := by gcongr
          _ = δ / 2 * (C0 / (C0 + 1)) := by field_simp
          _ ≤ δ / 2 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
          _ = δ / 2 := by ring
      calc _ = f k * (C0 * (δ / (2 * (C0 + 1) * (I + 1)) * I) + C0 * ((Cf + 1) * ∫ ζ in B, h ζ)) := by ring
        _ ≤ f k * (δ / 2 + δ / 2) := by gcongr
        _ = δ * f k := by ring
  -- the geometric mean
  set D := Cf * C1 * A1 * Cf + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨ρ, hρ⟩ := hsmall (η ^ 2 / D) (by positivity)
  refine ⟨ρ, fun k l hk => ?_⟩
  have b1 := hρ k l hk
  have b2 := hdecay k l
  have b3 := ratio_geom_56f hf k l
  have hfk := (hf.pos k).le
  set w := 1 + ‖k - l‖ with hw
  have hw0 : 0 < w := by positivity
  set s := Real.sqrt (f k * f l)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set X := ‖cross_56f f χ χ' k l‖
  have hX : 0 ≤ X := norm_nonneg _
  have hsq : X ^ 2 ≤ (η * s * w ^ (-(d + 1 : ℝ))) ^ 2 := by
    have c1 : X ^ 2 ≤ (η ^ 2 / D * f k) * (f k * (Cf * C1 * A1) * w ^ (-M)) := by
      rw [sq]; exact mul_le_mul b1 b2 hX (by positivity)
    have c2 : f k ^ 2 ≤ Cf * w ^ Mf * s ^ 2 := by
      have := pow_le_pow_left₀ hfk b3 2
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast (w ^ (Mf / 2)) 2, ← Real.rpow_mul hw0.le]
      congr 3; push_cast; ring
    have c3 : w ^ Mf * w ^ (-M) = (w ^ (-(d + 1 : ℝ))) ^ 2 := by
      rw [← Real.rpow_add hw0, ← Real.rpow_natCast (w ^ (-(d + 1 : ℝ))) 2, ← Real.rpow_mul hw0.le]
      congr 1; rw [hM]; push_cast; ring
    calc X ^ 2 ≤ (η ^ 2 / D * f k) * (f k * (Cf * C1 * A1) * w ^ (-M)) := c1
      _ = η ^ 2 / D * (Cf * C1 * A1) * w ^ (-M) * f k ^ 2 := by ring
      _ ≤ η ^ 2 / D * (Cf * C1 * A1) * w ^ (-M) * (Cf * w ^ Mf * s ^ 2) := by gcongr
      _ = η ^ 2 * (Cf * C1 * A1 * Cf / D) * (w ^ Mf * w ^ (-M)) * s ^ 2 := by ring
      _ ≤ η ^ 2 * 1 * (w ^ Mf * w ^ (-M)) * s ^ 2 := by
          gcongr; exact (div_le_one hD0).2 (by rw [hD]; linarith)
      _ = _ := by rw [c3]; ring
  exact (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 hsq

/-- `∑_{l∈S}(1+|lat(k-l)|)^{-(d+1)} ≤ 1 + C(2π/L)^{-(d+1)}`. -/
lemma row_sum_56f {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ),
    ∑ l ∈ S, (1 + ‖lat L k - lat L l‖) ^ (-(d + 1 : ℝ)) ≤ C := by
  obtain ⟨Cs, hCs, hsep⟩ := lattice_sep_sum (d := d) (M := d + 1) (by linarith)
  set aL := 2 * π / L
  have haL : 0 < aL := by positivity
  refine ⟨1 + Cs * aL ^ (-(d + 1 : ℝ)), by positivity, fun S k => ?_⟩
  classical
  have hdiff : ∀ l : Fin d → ℤ, lat L k - lat L l = lat L (k - l) := fun l => (lat_sub L l k).symm
  simp_rw [hdiff]
  have hinj : Set.InjOn (fun l => k - l) (S : Set (Fin d → ℤ)) := fun x _ y _ hxy => sub_right_injective hxy
  rw [← Finset.sum_image (f := fun m => (1 + ‖lat L m‖) ^ (-(d + 1 : ℝ))) hinj]
  set T := S.image fun l => k - l
  have h0 : (0 : Fin d → ℤ) ∉ T.erase 0 := Finset.notMem_erase _ _
  have h1 : ∑ m ∈ T, (1 + ‖lat L m‖) ^ (-(d + 1 : ℝ)) ≤ 1 + ∑ m ∈ T.erase 0, (1 + ‖lat L m‖) ^ (-(d + 1 : ℝ)) := by
    by_cases hT : (0 : Fin d → ℤ) ∈ T
    · rw [← Finset.add_sum_erase T _ hT]
      have : lat L (0 : Fin d → ℤ) = 0 := by ext i; simp [lat]
      rw [this, norm_zero, add_zero, Real.one_rpow]
    · rw [Finset.erase_eq_of_notMem hT]; linarith
  refine h1.trans (add_le_add le_rfl ?_)
  have := hsep aL haL _ h0
  simpa only [lat_eq] using this

/-- `⟪q_{ik}, q'_{jl}⟫ = Q(k,l)`. -/
lemma inner_cross_56f {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ χ' : E → ℝ}
    (hχ : IsTaper χ) (hχ' : IsTaper χ') (k l : E) : ⟪qVec f χ k, qVec f χ' l⟫_ℂ = cross_56f f χ χ' k l :=
  inner_vec hf.meas (fun ω => (hf.pos ω).le) (memLp_q hfi hχ k) (memLp_q hfi hχ' l)

set_option maxHeartbeats 800000 in
/-- **`lem:pd-gram`** (`supp/part2.tex`): `f` as in `ass:tr-density`(i)–(ii); finitely many tapers `χ_i`, not zero, `|χ_i| ≤ B`, each
supported in a cube of side `L`, `χ_iχ_j = 0` for `i ≠ j`, `L^dB²/∫χ_i² ≤ Γ`. For every `η > 0` there is `ρ` such that for every finite set
`S` of lattice points with `|k| ≥ ρ` and all coefficients, `‖∑_{i,k}c_{ik}ũ_{ik}‖² ≤ (Γ+η)∑|c_{ik}|²`, `ũ_{ik} = q_{ik}/‖q_{ik}‖` in
`L²(f)`. -/
theorem lem_pd_gram_56f {ι : Type*} [Fintype ι] {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    (hii : SlowVar f) {χ : ι → E → ℝ} (hχ : ∀ i, IsTaper (χ i)) (hne : ∀ i, ∃ x, χ i x ≠ 0) (a : ι → Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : ∀ i, Function.support (χ i) ⊆ cube (a i) L) (hdis : ∀ i j, i ≠ j → ∀ x, χ i x * χ j x = 0)
    {B : ℝ} (hB : ∀ i x, |χ i x| ≤ B) {Γ : ℝ} (hΓ : ∀ i, L ^ d * B ^ 2 / (∫ x, χ i x ^ 2) ≤ Γ) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n‖) → ∀ c : ι → (Fin d → ℤ) → ℂ,
      ‖∑ i, ∑ k ∈ S, c i k • ModelClose.nrmz ℂ (qVec f (χ i) (lat L k))‖ ^ 2 ≤ (Γ + η) * ∑ i, ∑ k ∈ S, ‖c i k‖ ^ 2 := by
  classical
  intro η hη
  have hne' : ∀ i, ∃ x, cplx (χ i) x ≠ 0 := fun i => by
    obtain ⟨x, hx⟩ := hne i; exact ⟨x, by simpa [cplx] using hx⟩
  -- a common lower bound of the norms
  have hq : ∀ i, ∃ c > 0, ∀ k : E, c * f k ≤ qnorm f (angFT (cplx (χ i))) k := fun i => qnorm_ge hf (hχ i).cplx (hne' i)
  choose cq hcq hql using hq
  obtain ⟨Cr, hCr, hrow⟩ := row_sum_56f (d := d) hL
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set c0 := ∑ i, (cq i)⁻¹ + 1 with hc0
  have hc00 : 0 < c0 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (inv_pos.2 (hcq i)).le) one_pos
  have hcqi : ∀ i, (cq i)⁻¹ ≤ c0 := fun i =>
    (Finset.single_le_sum (f := fun i => (cq i)⁻¹) (fun i _ => (inv_pos.2 (hcq i)).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  set η₁ := η / (2 * (c0 * Cr * (N + 1))) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have h1 : ∀ p : ι × ι, ∃ ρ : ℝ, p.1 ≠ p.2 → ∀ k l : E, ρ ≤ ‖k‖ → ‖cross_56f f (χ p.1) (χ p.2) k l‖ ≤
      η₁ * Real.sqrt (f k * f l) * (1 + ‖k - l‖) ^ (-(d + 1 : ℝ)) := fun p => by
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨ρ, hρ⟩ := cross_unif_56f hf hii (hχ p.1) (hχ p.2) (hdis _ _ hp) η₁ hη₁0
      exact ⟨ρ, fun _ => hρ⟩
  have h2 : ∀ i, ∃ ρ : ℝ, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n‖) →
      ∀ B : ℝ, (∀ x, |χ i x| ≤ B) → ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f (χ i) (lat L k) (lat L l)‖ ≤
        (L ^ d * B ^ 2 / (∫ x, χ i x ^ 2) + η / 2) * ∑ n ∈ S, ‖c n‖ ^ 2 := fun i =>
    gram_op_asymp hf hii (hχ i) (hne i) (a i) hL (hsupp i) (η / 2) (by positivity)
  choose ρ1 hρ1 using h1
  choose ρ2 hρ2 using h2
  set ρ := ∑ p, |ρ1 p| + ∑ i, |ρ2 i| with hρ
  have hρa : ∀ p, ρ1 p ≤ ρ := fun p => (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |ρ1 p|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hρb : ∀ i, ρ2 i ≤ ρ := fun i => (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |ρ2 i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine ⟨ρ, fun S hS c => ?_⟩
  set v : ι → (Fin d → ℤ) → Lp ℂ 2 (wμ volume f) := fun i k => ModelClose.nrmz ℂ (qVec f (χ i) (lat L k)) with hv
  set H : ι → Lp ℂ 2 (wμ volume f) := fun i => ∑ k ∈ S, c i k • v i k with hH
  set T : ι → ℝ := fun i => ∑ k ∈ S, ‖c i k‖ ^ 2 with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- diagonal blocks
  have hdiag : ∀ i, ‖H i‖ ^ 2 ≤ (Γ + η / 2) * T i := by
    intro i
    have hin : ∀ k l, ⟪v i k, v i l⟫_ℂ = gramT f (χ i) (lat L k) (lat L l) := by
      intro k l
      simp only [v, ModelClose.nrmz, inner_smul_left, inner_smul_right, norm_qVec hf hfi (hχ i),
        inner_qVec hf.meas (fun ω => (hf.pos ω).le) hfi (hχ i), gramT]
      have hq0 : ∀ k, 0 ≤ qnorm f (angFT (cplx (χ i))) k := fun k => le_trans (mul_nonneg (hcq i).le (hf.pos k).le) (hql i k)
      rw [Real.sqrt_mul (hq0 _), map_inv₀]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
      push_cast
      rw [div_eq_mul_inv, mul_inv]; ring
    have h3 : ((‖H i‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c i k) * c i l * gramT f (χ i) (lat L k) (lat L l) := by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (H i)
      rw [show ((‖H i‖ ^ 2 : ℝ) : ℂ) = ((‖H i‖ : ℝ) : ℂ) ^ 2 by push_cast; rfl]
      refine h4.symm.trans ?_
      simp only [H]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_left, inner_smul_right, hin]; ring
    have h5 := hρ2 i S (fun n hn => (hρb i).trans (hS n hn)) B (hB i) (c i)
    rw [← h3, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith [hΓ i]) (hT0 i))
  -- cross blocks
  have hcross : ∀ i j, i ≠ j → ‖⟪H i, H j⟫_ℂ‖ ≤ c0 * η₁ * Cr * ((T i + T j) / 2) := by
    intro i j hij
    set φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => c0 * η₁ * (1 + ‖lat L k - lat L l‖) ^ (-(d + 1 : ℝ)) with hφ
    have hent : ∀ k ∈ S, ∀ l, ‖⟪v i k, v j l⟫_ℂ‖ ≤ φ k l := by
      intro k hk l
      have h6 := hρ1 (i, j) hij (lat L k) (lat L l) ((hρa _).trans (hS k hk))
      simp only [v, ModelClose.nrmz, inner_smul_left, inner_smul_right, inner_cross_56f hf hfi (hχ i) (hχ j)]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_inv, norm_inv]
      simp only [RCLike.norm_ofReal, abs_norm]
      rw [norm_qVec hf hfi (hχ i), norm_qVec hf hfi (hχ j)]
      have hk1 := hql i (lat L k)
      have hl1 := hql j (lat L l)
      have hfk := hf.pos (lat L k)
      have hfl := hf.pos (lat L l)
      have s1 : (Real.sqrt (qnorm f (angFT (cplx (χ i))) (lat L k)))⁻¹ ≤ (Real.sqrt (cq i * f (lat L k)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (mul_pos (hcq i) hfk)) (Real.sqrt_le_sqrt hk1)
      have s2 : (Real.sqrt (qnorm f (angFT (cplx (χ j))) (lat L l)))⁻¹ ≤ (Real.sqrt (cq j * f (lat L l)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (mul_pos (hcq j) hfl)) (Real.sqrt_le_sqrt hl1)
      set P := (1 + ‖lat L k - lat L l‖) ^ (-(d + 1 : ℝ))
      have hP : 0 ≤ P := by positivity
      have s3 : (Real.sqrt (cq i * f (lat L k)))⁻¹ * (Real.sqrt (cq j * f (lat L l)))⁻¹ * Real.sqrt (f (lat L k) * f (lat L l)) ≤ c0 := by
        rw [Real.sqrt_mul (hcq i).le, Real.sqrt_mul (hcq j).le, Real.sqrt_mul hfk.le, mul_inv, mul_inv]
        have e1 := (Real.sqrt_pos.2 hfk).ne'
        have e2 := (Real.sqrt_pos.2 hfl).ne'
        have e3 : (Real.sqrt (cq i))⁻¹ * (Real.sqrt (f (lat L k)))⁻¹ * ((Real.sqrt (cq j))⁻¹ * (Real.sqrt (f (lat L l)))⁻¹) *
            (Real.sqrt (f (lat L k)) * Real.sqrt (f (lat L l))) = (Real.sqrt (cq i))⁻¹ * (Real.sqrt (cq j))⁻¹ := by field_simp
        rw [e3]
        have e4 : ((Real.sqrt (cq i))⁻¹) ^ 2 ≤ c0 := by rw [inv_pow, Real.sq_sqrt (hcq i).le]; exact hcqi i
        have e5 : ((Real.sqrt (cq j))⁻¹) ^ 2 ≤ c0 := by rw [inv_pow, Real.sq_sqrt (hcq j).le]; exact hcqi j
        nlinarith [sq_nonneg ((Real.sqrt (cq i))⁻¹ - (Real.sqrt (cq j))⁻¹)]
      calc _ ≤ (Real.sqrt (cq j * f (lat L l)))⁻¹ * ((Real.sqrt (cq i * f (lat L k)))⁻¹ *
            (η₁ * Real.sqrt (f (lat L k) * f (lat L l)) * P)) := by gcongr
        _ = (Real.sqrt (cq i * f (lat L k)))⁻¹ * (Real.sqrt (cq j * f (lat L l)))⁻¹ * Real.sqrt (f (lat L k) * f (lat L l)) *
            (η₁ * P) := by ring
        _ ≤ c0 * (η₁ * P) := mul_le_mul_of_nonneg_right s3 (by positivity)
        _ = φ k l := by simp only [φ, P]; ring
    have hφ0 : ∀ k l, 0 ≤ φ k l := fun k l => by simp only [φ]; positivity
    have hφsym : ∀ k l, φ k l = φ l k := fun k l => by simp only [φ]; rw [norm_sub_rev]
    have hφr : ∀ k, ∑ l ∈ S, φ k l ≤ c0 * η₁ * Cr := fun k => by
      simp only [φ]; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow S k) (by positivity)
    have h7 : ⟪H i, H j⟫_ℂ = ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c i k) * (c j l * ⟪v i k, v j l⟫_ℂ) := by
      simp only [H]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_left, inner_smul_right]
    rw [h7]
    calc _ ≤ ∑ k ∈ S, ∑ l ∈ S, (‖c i k‖ ^ 2 * φ k l + ‖c j l‖ ^ 2 * φ k l) / 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have h8 := hent k hk l
          have h9 := hφ0 k l
          calc ‖c i k‖ * (‖c j l‖ * ‖⟪v i k, v j l⟫_ℂ‖) ≤ ‖c i k‖ * (‖c j l‖ * φ k l) := by gcongr
            _ ≤ _ := by nlinarith [mul_nonneg h9 (sq_nonneg (‖c i k‖ - ‖c j l‖))]
      _ = ((∑ k ∈ S, ‖c i k‖ ^ 2 * ∑ l ∈ S, φ k l) + ∑ l ∈ S, ‖c j l‖ ^ 2 * ∑ k ∈ S, φ k l) / 2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm (s := S) (t := S) (f := fun l k => ‖c j l‖ ^ 2 * φ k l), ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ ((∑ k ∈ S, ‖c i k‖ ^ 2 * (c0 * η₁ * Cr)) + ∑ l ∈ S, ‖c j l‖ ^ 2 * (c0 * η₁ * Cr)) / 2 := by
          have g1 : ∑ k ∈ S, ‖c i k‖ ^ 2 * ∑ l ∈ S, φ k l ≤ ∑ k ∈ S, ‖c i k‖ ^ 2 * (c0 * η₁ * Cr) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hφr k) (sq_nonneg _)
          have g2 : ∑ l ∈ S, ‖c j l‖ ^ 2 * ∑ k ∈ S, φ k l ≤ ∑ l ∈ S, ‖c j l‖ ^ 2 * (c0 * η₁ * Cr) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (by simp_rw [hφsym _ l]; exact hφr l) (sq_nonneg _)
          linarith
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; simp only [T]; ring
  -- the union
  have hexp : ‖∑ i, H i‖ ^ 2 ≤ ∑ i, ‖H i‖ ^ 2 + ∑ i, ∑ j, (if i = j then 0 else ‖⟪H i, H j⟫_ℂ‖) := by
    have h10 : (‖∑ i, H i‖ ^ 2 : ℝ) = (⟪∑ i, H i, ∑ j, H j⟫_ℂ).re := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h10, sum_inner, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    have h11 : ‖H i‖ ^ 2 = ∑ j, if i = j then ‖H i‖ ^ 2 else 0 := by simp
    rw [h11, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, add_zero]
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    · simp only [hij, ite_false, zero_add]
      exact (Complex.re_le_norm _)
  refine hexp.trans ?_
  have hTs : 0 ≤ ∑ i, T i := Finset.sum_nonneg fun i _ => hT0 i
  have hκ : 0 ≤ c0 * η₁ * Cr := by positivity
  have hcr2 : ∑ i, ∑ j, (if i = j then 0 else ‖⟪H i, H j⟫_ℂ‖) ≤ c0 * η₁ * Cr * N * ∑ i, T i := by
    calc _ ≤ ∑ i, ∑ j, c0 * η₁ * Cr * ((T i + T j) / 2) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · have := hT0 i; have := hT0 j; positivity
          · exact hcross i j hij
      _ = c0 * η₁ * Cr * N * ∑ i, T i := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum]; ring
  have hκη : c0 * η₁ * Cr * N ≤ η / 2 := by
    rw [hη₁]
    calc c0 * (η / (2 * (c0 * Cr * (N + 1)))) * Cr * N = η / 2 * (N / (N + 1)) := by field_simp
      _ ≤ η / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = η / 2 := mul_one _
  calc ∑ i, ‖H i‖ ^ 2 + ∑ i, ∑ j, (if i = j then 0 else ‖⟪H i, H j⟫_ℂ‖) ≤
        ∑ i, (Γ + η / 2) * T i + c0 * η₁ * Cr * N * ∑ i, T i := add_le_add (Finset.sum_le_sum fun i _ => hdiag i) hcr2
    _ ≤ (Γ + η / 2) * ∑ i, T i + η / 2 * ∑ i, T i := by
        rw [← Finset.mul_sum]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hκη hTs)
    _ = _ := by simp only [T]; ring

end MLEJets.DensityR56f
