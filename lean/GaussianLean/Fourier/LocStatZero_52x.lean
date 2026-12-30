import Mathlib
import GaussianLean.Fourier.LocalStationarity

/-!
# Lemma `lem:locstat` without derivatives

Companion paper, Lemma `lem:locstat`: `|r_{k,k+m}|² → |ρ_χ(m)|²` as `|k| → ∞`. The library's version
(`lem_locstat_local`) has the paper's rate `O((1+|m|)^{-M}|k|^{-1})` and needs the (B2) gradient bound
`‖∇f(ω)‖ ≤ L|ω|^{-1} f(ω)`. For the central limit theorem only the limit is used (Step 2, item 3, uniformly on
`|m| ≤ r`), and it follows from a **zeroth-order** hypothesis, the small relative shift

  `ShiftSmall_52x f q`: for every `δ > 0` there is `ρ` with `|f(k+η) - f(k)| ≤ δ(1+|η|)^q f(k)` for `|k| ≥ ρ`
  and all `η`,

which holds for densities that are asymptotically a continuous function on the sphere times a power of `|ω|`
(no derivatives). Proof: `Σ_{k,k+m}/f(k) → P(m)`, `v_k/f(k) → P(0)`, `v_{k+m}/f(k) → P(0)` uniformly on `|m| ≤ r`
(`shift_integral_le_52x`), then the quotient perturbation bound of the library (`abs_div_sub_div_le`).

* `shift_integral_le_52x`, **`locstat_unif_of_shiftSmall_52x`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Real MeasureTheory Complex
open scoped ComplexConjugate

namespace GaussianLean.ContPathR52x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Small relative shifts** of the spectral density, uniformly far out. -/
def ShiftSmall_52x (f : V → ℝ) (q : ℝ) : Prop :=
  ∀ δ > 0, ∃ ρ : ℝ, ∀ k : V, ρ ≤ ‖k‖ → ∀ η : V, |f (k + η) - f k| ≤ δ * (1 + ‖η‖) ^ q * f k

lemma one_add_norm_add_rpow_le_52x {q : ℝ} (hq : 0 ≤ q) (w η : V) :
    (1 + ‖w + η‖) ^ q ≤ (1 + ‖w‖) ^ q * (1 + ‖η‖) ^ q := by
  rw [← mul_rpow (by positivity) (by positivity)]
  refine rpow_le_rpow (by positivity) ?_ hq
  nlinarith [norm_add_le w η, norm_nonneg w, norm_nonneg η, mul_nonneg (norm_nonneg w) (norm_nonneg η)]

/-- `∫ f(k+w+η) A(η) conj(A(η-m)) dη = f(k)(P(m) + O(δ(1+|w|)^q))` under a relative shift bound at `k`. -/
theorem shift_integral_le_52x {f : V → ℝ} (hfm : Measurable f) {q : ℝ} (hq : 0 ≤ q) {A : V → ℂ}
    (hA : RapidDecay A) (hAc : Continuous A) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (k w m : V) (δ : ℝ), 0 ≤ δ → 0 ≤ f k →
      (∀ η, |f (k + η) - f k| ≤ δ * (1 + ‖η‖) ^ q * f k) →
      ‖(∫ η, (f (k + w + η) : ℂ) * A η * conj (A (η - m))) - (f k : ℂ) * corrP A m‖ ≤
        δ * (1 + ‖w‖) ^ q * f k * Cst := by
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  obtain ⟨CA, hCA0, hCA⟩ := hA.nonneg_const (N + q)
  obtain ⟨CB, hCB0, hCB⟩ := hA.nonneg_const 0
  set I : ℝ := ∫ η : V, (1 + ‖η‖) ^ (-N)
  have hI0 : 0 ≤ I := integral_nonneg fun η => by positivity
  refine ⟨CA * CB * I, by positivity, fun k w m δ hδ hfk hsh => ?_⟩
  have hAc' : Continuous fun η => A η * conj (A (η - m)) :=
    hAc.mul (continuous_conj.comp (hAc.comp (continuous_id.sub continuous_const)))
  have hbAA : ∀ η, ‖A η * conj (A (η - m))‖ ≤ CA * CB * (1 + ‖η‖) ^ (-N) := by
    intro η
    rw [norm_mul, Complex.norm_conj]
    have h1 := hCA η
    have h2 := hCB (η - m)
    rw [neg_zero, rpow_zero, mul_one] at h2
    have hw1 : (1 + ‖η‖) ^ (-(N + q)) ≤ (1 + ‖η‖) ^ (-N) :=
      rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (by linarith)
    calc ‖A η‖ * ‖A (η - m)‖ ≤ (CA * (1 + ‖η‖) ^ (-(N + q))) * CB :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (CA * (1 + ‖η‖) ^ (-N)) * CB := by gcongr
      _ = _ := by ring
  have hAA : Integrable (fun η => A η * conj (A (η - m))) :=
    ((integrable_one_add_norm hN).const_mul (CA * CB)).mono' hAc'.aestronglyMeasurable
      (Filter.Eventually.of_forall hbAA)
  set D : V → ℂ := fun η => ((f (k + w + η) - f k : ℝ) : ℂ) * (A η * conj (A (η - m)))
  set B := δ * (1 + ‖w‖) ^ q * f k * (CA * CB)
  have hD : ∀ η, ‖D η‖ ≤ B * (1 + ‖η‖) ^ (-N) := by
    intro η
    simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have h0 := hsh (w + η)
    rw [← add_assoc] at h0
    have hP : 0 < 1 + ‖η‖ := by positivity
    have hw := one_add_norm_add_rpow_le_52x hq w η
    have h1 := hCA η
    have h2 := hCB (η - m)
    rw [neg_zero, rpow_zero, mul_one] at h2
    have hqq : (1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-(N + q)) = (1 + ‖η‖) ^ (-N) := by
      rw [← rpow_add hP]; ring_nf
    calc |f (k + w + η) - f k| * (‖A η‖ * ‖A (η - m)‖)
        ≤ (δ * ((1 + ‖w‖) ^ q * (1 + ‖η‖) ^ q) * f k) * ((CA * (1 + ‖η‖) ^ (-(N + q))) * CB) := by
          refine mul_le_mul (h0.trans ?_) (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
          gcongr
      _ = B * ((1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-(N + q))) := by simp only [B]; ring
      _ = _ := by rw [hqq]
  have hDint : Integrable D := by
    refine ((integrable_one_add_norm hN).const_mul B).mono' ?_ (Filter.Eventually.of_forall hD)
    exact (((Complex.measurable_ofReal.comp ((hfm.comp (measurable_const_add (k + w))).sub
      measurable_const)).aestronglyMeasurable).mul hAc'.aestronglyMeasurable)
  have hsplit : (∫ η, (f (k + w + η) : ℂ) * A η * conj (A (η - m))) - (f k : ℂ) * corrP A m = ∫ η, D η := by
    have e : (fun η => (f (k + w + η) : ℂ) * A η * conj (A (η - m))) =
        fun η => D η + (f k : ℂ) * (A η * conj (A (η - m))) := by
      funext η; simp only [D]; push_cast; ring
    rw [e, integral_add hDint (hAA.const_mul _), integral_const_mul, corrP]
    ring
  rw [hsplit]
  calc ‖∫ η, D η‖ ≤ ∫ η, B * (1 + ‖η‖) ^ (-N) :=
        norm_integral_le_of_norm_le ((integrable_one_add_norm hN).const_mul B)
          (Filter.Eventually.of_forall hD)
    _ = B * I := integral_const_mul _ _
    _ = _ := by simp only [B, I]; ring

/-- **Lemma `lem:locstat`, qualitative and uniform on `|m| ≤ r`, without derivatives**: under the two-sided bound
(lower half) of Assumption A and small relative shifts, `|r_{k,k+m}|² → |ρ(m)|²` uniformly on `|m| ≤ r` as `|k| → ∞`. -/
theorem locstat_unif_of_shiftSmall_52x {f : V → ℝ} {c s q : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hfm : Measurable f)
    (hq : 0 ≤ q) (hS : ShiftSmall_52x f q) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    (hA0 : ∃ η, A η ≠ 0) :
    ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ k m : V, ρ ≤ ‖k‖ → ‖m‖ ≤ r → |corrSq f A k m - rhoSq A m| ≤ η := by
  have hfpos : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  obtain ⟨Cst, hCst0, hCst⟩ := shift_integral_le_52x hfm hq hA hAc
  obtain ⟨KP0, hKP0⟩ := corrP_decay hA (M := 0) le_rfl
  set KP := max KP0 0
  have hKP : ∀ m, ‖corrP A m‖ ≤ KP := fun m => by
    have := hKP0 m; rw [neg_zero, rpow_zero, mul_one] at this; exact this.trans (le_max_left _ _)
  have hKP' : 0 ≤ KP := le_max_right _ _
  obtain ⟨η₀, hη₀⟩ := hA0
  set P0 := ∫ η, ‖A η‖ ^ 2
  have hP0 : 0 < P0 := by
    have := integral_weight_normSq_pos hA hAc hη₀ 0
    simpa using this
  intro ε hε r
  set B' := (2 * KP + P0) * 4 / P0 ^ 2 + KP ^ 2 * (3 * P0) * 4 / P0 ^ 4
  have hB' : 0 ≤ B' := by positivity
  set θ := min (P0 / 2) (ε / (B' + 1))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθP : θ ≤ P0 / 2 := min_le_left _ _
  have hθB : θ * B' ≤ ε := by
    have h1 : θ ≤ ε / (B' + 1) := min_le_right _ _
    calc θ * B' ≤ ε / (B' + 1) * B' := mul_le_mul_of_nonneg_right h1 hB'
      _ ≤ ε / (B' + 1) * (B' + 1) := by gcongr; linarith
      _ = ε := by field_simp
  set r' := max r 0
  have hr' : 0 ≤ r' := le_max_right _ _
  have hden : (1 + r') ^ q * Cst + 1 ≠ 0 := by positivity
  set δ := θ / ((1 + r') ^ q * Cst + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ0, hρ0⟩ := hS δ hδ
  refine ⟨ρ0 + r', fun k m hk hm => ?_⟩
  have hm' : ‖m‖ ≤ r' := hm.trans (le_max_left _ _)
  have hk0 : ρ0 ≤ ‖k‖ := by linarith [le_max_right r 0]
  have hsh := hρ0 k hk0
  set F := f k
  have hF : 0 < F := hfpos k
  -- the three normalized errors
  have hδw : ∀ w : V, ‖w‖ ≤ r' → δ * (1 + ‖w‖) ^ q * Cst ≤ θ := by
    intro w hw
    have h1 : (1 + ‖w‖) ^ q ≤ (1 + r') ^ q := rpow_le_rpow (by positivity) (by linarith) hq
    have h2 : δ * ((1 + r') ^ q * Cst + 1) = θ := by simp only [δ]; field_simp [hden]
    have h3 : δ * (1 + ‖w‖) ^ q * Cst ≤ δ * ((1 + r') ^ q * Cst + 1) := by
      have : (1 + ‖w‖) ^ q * Cst ≤ (1 + r') ^ q * Cst + 1 := by
        have := mul_le_mul_of_nonneg_right h1 hCst0; linarith
      calc δ * (1 + ‖w‖) ^ q * Cst = δ * ((1 + ‖w‖) ^ q * Cst) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  have herr : ∀ w m' : V, ‖w‖ ≤ r' →
      ‖(∫ η, (f (k + w + η) : ℂ) * A η * conj (A (η - m'))) - (F : ℂ) * corrP A m'‖ ≤ θ * F := by
    intro w m' hw
    refine (hCst k w m' δ hδ.le hF.le hsh).trans ?_
    have := hδw w hw
    calc δ * (1 + ‖w‖) ^ q * F * Cst = (δ * (1 + ‖w‖) ^ q * Cst) * F := by ring
      _ ≤ θ * F := mul_le_mul_of_nonneg_right this hF.le
  set Sg := locCov f A A k (k + m)
  set vk := locVar f A k
  set vkm := locVar f A (k + m)
  have eS : Sg = ∫ η, (f (k + 0 + η) : ℂ) * A η * conj (A (η - m)) := by
    simp only [add_zero]; exact locCov_shift A k m
  have eV : (vk : ℂ) = ∫ η, (f (k + 0 + η) : ℂ) * A η * conj (A (η - 0)) := by
    rw [← locCov_self, add_zero, ← locCov_shift A k 0, add_zero]
  have eW : (vkm : ℂ) = ∫ η, (f (k + m + η) : ℂ) * A η * conj (A (η - 0)) := by
    rw [← locCov_self, ← locCov_shift A (k + m) 0, add_zero]
  have hP0c : corrP A 0 = (P0 : ℂ) := corrP_zero A
  have hX : ‖Sg / F - corrP A m‖ ≤ θ := by
    have h := herr 0 m (by simpa using hr')
    rw [← eS] at h
    rw [show Sg / F - corrP A m = (Sg - (F : ℂ) * corrP A m) / F by field_simp, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF, div_le_iff₀ hF]
    exact h
  have hreal : ∀ v : ℝ, ‖(v : ℂ) - (F : ℂ) * corrP A 0‖ = |v - F * P0| := fun v => by
    rw [hP0c, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hY : |vk / F - P0| ≤ θ := by
    have h := herr 0 0 (by simpa using hr')
    rw [← eV, hreal] at h
    rw [show vk / F - P0 = (vk - F * P0) / F by field_simp, abs_div, abs_of_pos hF, div_le_iff₀ hF]
    exact h
  have hZ : |vkm / F - P0| ≤ θ := by
    have h := herr m 0 hm'
    rw [← eW, hreal] at h
    rw [show vkm / F - P0 = (vkm - F * P0) / F by field_simp, abs_div, abs_of_pos hF, div_le_iff₀ hF]
    exact h
  set X := Sg / F
  set Y := vk / F
  set Z := vkm / F
  have hY2 : P0 / 2 ≤ Y := by have := (abs_le.1 hY).1; linarith
  have hZ2 : P0 / 2 ≤ Z := by have := (abs_le.1 hZ).1; linarith
  have hvk0 : 0 < vk := by
    have : 0 < Y := lt_of_lt_of_le (by positivity) hY2
    simpa [Y, div_pos_iff, hF] using this
  have hvkm0 : 0 < vkm := by
    have : 0 < Z := lt_of_lt_of_le (by positivity) hZ2
    simpa [Z, div_pos_iff, hF] using this
  have hcorr : corrSq f A k m = ‖X‖ ^ 2 / (Y * Z) := by
    show ‖Sg‖ ^ 2 / (vk * vkm) = _
    simp only [X, Y, Z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]
    field_simp
  have hrho : rhoSq A m = ‖corrP A m‖ ^ 2 / P0 ^ 2 := rfl
  rw [hcorr, hrho]
  have hQ1 : |‖X‖ ^ 2 - ‖corrP A m‖ ^ 2| ≤ θ * (2 * KP + P0) := by
    have h1 : |‖X‖ - ‖corrP A m‖| ≤ θ := (abs_norm_sub_norm_le _ _).trans hX
    have hXn : ‖X‖ ≤ ‖corrP A m‖ + θ := by have := (abs_le.1 h1).2; linarith
    have h2 : ‖X‖ + ‖corrP A m‖ ≤ 2 * KP + P0 := by linarith [hKP m]
    have e : ‖X‖ ^ 2 - ‖corrP A m‖ ^ 2 = (‖X‖ - ‖corrP A m‖) * (‖X‖ + ‖corrP A m‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X‖ + ‖corrP A m‖)]
    exact mul_le_mul h1 h2 (by positivity) hθ.le
  have hQ2 : ‖corrP A m‖ ^ 2 ≤ KP ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hKP m) 2
  have hQ3 : |Y * Z - P0 ^ 2| ≤ θ * (3 * P0) := by
    have e : Y * Z - P0 ^ 2 = (Y - P0) * Z + P0 * (Z - P0) := by ring
    rw [e]
    have hZ0 : 0 ≤ Z := le_trans (by positivity) hZ2
    have hZu : Z ≤ 2 * P0 := by have := (abs_le.1 hZ).2; linarith
    calc |(Y - P0) * Z + P0 * (Z - P0)| ≤ |Y - P0| * Z + P0 * |Z - P0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hZ0, abs_of_pos hP0]
      _ ≤ θ * (2 * P0) + P0 * θ := by gcongr
      _ = θ * (3 * P0) := by ring
  have hwl : P0 ^ 2 / 4 ≤ Y * Z := by
    calc P0 ^ 2 / 4 = (P0 / 2) * (P0 / 2) := by ring
      _ ≤ Y * Z := mul_le_mul hY2 hZ2 (by positivity) (by linarith)
  have hmain := abs_div_sub_div_le (u := ‖X‖ ^ 2) (u₀ := ‖corrP A m‖ ^ 2) (w := Y * Z) (w₀ := P0 ^ 2)
    (wl := P0 ^ 2 / 4) (by positivity) hwl (by positivity) hQ1 (sq_nonneg _) hQ2 hQ3
  refine hmain.trans (le_trans (le_of_eq ?_) hθB)
  simp only [B']
  field_simp

end GaussianLean.ContPathR52x
