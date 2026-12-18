import Mathlib

/-!
# Limits of correlation (normalized Gram) entries

* `corr_entry_rescale`: the normalized entry `J_{ab}/(J_{aa}J_{bb})^{1/2}`, written `(1/√J_{aa}) J_{ab} (1/√J_{bb})`, is
  invariant under `J_{ab} = k_a k_b M_{ab}` with `k > 0`;
* `tendsto_corr_entry`: if `M_{aa} → g_{aa} > 0`, `M_{bb} → g_{bb} > 0`, `M_{ab} → g_{ab}` (any filter) and
  `J_{ab} = k_a k_b M_{ab}`, `k > 0`, then the normalized entry of `J` tends to `g_{ab}/(g_{aa}g_{bb})^{1/2}`;
* `corr_diag_self`: unit diagonal;
* `tendsto_integral_mul_of_dominated`: dominated convergence for the Gram entries `∫ F_n G_n → ∫ F G` with an
  a.e. bound `|F_n|, |G_n| ≤ D`, `D² ∈ L¹`; `integrable_mul_of_dominated_limit`: then `F G ∈ L¹`.

Used for normalized Whittle informations (`thm:gammaS`(b) of the MLE-jets paper).
-/

namespace GaussianLean

open Filter Topology MeasureTheory

/-- Normalized entries are invariant under positive rescaling of the coordinates. -/
lemma corr_entry_rescale {ka kb Maa Mbb Mab : ℝ} (hka : 0 < ka) (hkb : 0 < kb) (ha : 0 < Maa) (hb : 0 < Mbb) :
    (1 / √(ka * ka * Maa)) * (ka * kb * Mab) * (1 / √(kb * kb * Mbb)) = Mab / √(Maa * Mbb) := by
  rw [Real.sqrt_mul (mul_self_nonneg ka), Real.sqrt_mul_self hka.le, Real.sqrt_mul (mul_self_nonneg kb),
    Real.sqrt_mul_self hkb.le, Real.sqrt_mul ha.le]
  have := Real.sqrt_pos.2 ha
  have := Real.sqrt_pos.2 hb
  field_simp

/-- Unit diagonal of a normalized matrix. -/
lemma corr_diag_self {J : ℝ} (hJ : 0 < J) : (1 / √J) * J * (1 / √J) = 1 := by
  have h := Real.mul_self_sqrt hJ.le
  have := Real.sqrt_pos.2 hJ
  field_simp
  linarith

/-- **Limit of a normalized entry.** -/
theorem tendsto_corr_entry {ι : Type*} {l : Filter ι} {ka kb Maa Mbb Mab : ι → ℝ} {gaa gbb gab : ℝ}
    (hka : ∀ᶠ i in l, 0 < ka i) (hkb : ∀ᶠ i in l, 0 < kb i)
    (haa : Tendsto Maa l (𝓝 gaa)) (hbb : Tendsto Mbb l (𝓝 gbb)) (hab : Tendsto Mab l (𝓝 gab))
    (hga : 0 < gaa) (hgb : 0 < gbb) :
    Tendsto (fun i => (1 / √(ka i * ka i * Maa i)) * (ka i * kb i * Mab i) * (1 / √(kb i * kb i * Mbb i))) l
      (𝓝 (gab / √(gaa * gbb))) := by
  have hpa := haa.eventually (lt_mem_nhds hga)
  have hpb := hbb.eventually (lt_mem_nhds hgb)
  have hlim : Tendsto (fun i => Mab i / √(Maa i * Mbb i)) l (𝓝 (gab / √(gaa * gbb))) :=
    hab.div ((haa.mul hbb).sqrt) (Real.sqrt_pos.2 (mul_pos hga hgb)).ne'
  refine hlim.congr' ?_
  filter_upwards [hka, hkb, hpa, hpb] with i h1 h2 h3 h4
  exact (corr_entry_rescale h1 h2 h3 h4).symm

/-- **Dominated convergence for Gram entries** (any countably generated filter, e.g. `n → ∞` or `h → 0⁺`;
a.e. bounds): `F_i → F₀`, `G_i → G₀` a.e., `|F_i|, |G_i| ≤ D` eventually, `D²` integrable, give
`∫ F_i G_i → ∫ F₀ G₀`. -/
theorem tendsto_integral_mul_of_dominated {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {F G : ι → α → ℝ} {F₀ G₀ D : α → ℝ}
    (hFm : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ) (hGm : ∀ᶠ n in l, AEStronglyMeasurable (G n) μ)
    (hF : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) l (𝓝 (F₀ w)))
    (hG : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) l (𝓝 (G₀ w)))
    (hFD : ∀ᶠ n in l, ∀ᵐ w ∂μ, |F n w| ≤ D w) (hGD : ∀ᶠ n in l, ∀ᵐ w ∂μ, |G n w| ≤ D w)
    (hD : Integrable (fun w => D w ^ 2) μ) :
    Tendsto (fun n => ∫ w, F n w * G n w ∂μ) l (𝓝 (∫ w, F₀ w * G₀ w ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => D w ^ 2) ?_ ?_ hD ?_
  · filter_upwards [hFm, hGm] with n h1 h2 using h1.mul h2
  · filter_upwards [hFD, hGD] with n h1 h2
    filter_upwards [h1, h2] with w hw1 hw2
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hw1 hw2 (abs_nonneg _) ((abs_nonneg _).trans hw1)
  · filter_upwards [hF, hG] with w h1 h2 using h1.mul h2

/-- The a.e. limit of functions eventually bounded by `D` is bounded by `D` a.e. -/
lemma ae_abs_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ} {F₀ D : α → ℝ}
    (hF : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (F₀ w)))
    (hFD : ∀ᶠ n in atTop, ∀ᵐ w ∂μ, |F n w| ≤ D w) : ∀ᵐ w ∂μ, |F₀ w| ≤ D w := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hFD
  have hall : ∀ᵐ w ∂μ, ∀ n : ℕ, |F (n + N) w| ≤ D w := ae_all_iff.2 fun n => hN _ (by omega)
  filter_upwards [hF, hall] with w h1 h2
  have h3 : Tendsto (fun n => |F (n + N) w|) atTop (𝓝 |F₀ w|) :=
    ((h1.comp (tendsto_add_atTop_nat N)).abs)
  exact le_of_tendsto' h3 h2

/-- Limits of dominated sequences have integrable products. -/
theorem integrable_mul_of_dominated_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : ℕ → α → ℝ} {F₀ G₀ D : α → ℝ}
    (hFm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ) (hGm : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) μ)
    (hF : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (F₀ w)))
    (hG : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop (𝓝 (G₀ w)))
    (hFD : ∀ᶠ n in atTop, ∀ᵐ w ∂μ, |F n w| ≤ D w) (hGD : ∀ᶠ n in atTop, ∀ᵐ w ∂μ, |G n w| ≤ D w)
    (hD : Integrable (fun w => D w ^ 2) μ) : Integrable (fun w => F₀ w * G₀ w) μ := by
  have hF₀ : AEStronglyMeasurable F₀ μ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hFm
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hN (n + N) (by omega))
      (by filter_upwards [hF] with w h using h.comp (tendsto_add_atTop_nat N))
  have hG₀ : AEStronglyMeasurable G₀ μ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hGm
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hN (n + N) (by omega))
      (by filter_upwards [hG] with w h using h.comp (tendsto_add_atTop_nat N))
  refine hD.mono' (hF₀.mul hG₀) ?_
  filter_upwards [ae_abs_le_of_tendsto hF hFD, ae_abs_le_of_tendsto hG hGD] with w h1 h2
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

end GaussianLean
