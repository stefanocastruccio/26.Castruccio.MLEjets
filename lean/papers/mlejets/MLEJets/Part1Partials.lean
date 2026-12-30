import Mathlib
import MLEJets.Skeleton.Part1
import GaussianLean.Quadrature.QuadleakOrders
import GaussianLean.Traces.DyadicTail
import GaussianLean.Matrices.RankOneTrace
import AsymptoticStats.AeTailSummable

/-!
# Part 1: `lem:quadleak`, `prop:quorders` (and `prop:gdconc`) assembled from named inputs

Paper: `part1.tex`, Lemma `lem:quadleak`, Propositions `prop:quorders`, `prop:gdconc`.

* `lem_quadleak_II`: design (II) of `lem:quadleak` in full, with `δ_Y(h)` taken as the admissible
  `∫ min(4, (ρh)²|ω|²) dμ` (`delta_le_spectral`); inputs: the rate `QuadleakDeltaRate`
  (`δ_Y(h) ≤ Ch^s{1 + log(1/h)}^{1{2β-d=2}}`, a radial-integral computation) and the lower bound
  `QuadleakIILower` (spectral representation and averaging over the cubes, with the sinc inequality
  `sinc_prod_lower'`). Design (I) is fully proved in `GaussianLean.Quadrature.QuadratureError`.
* `prop:quorders`: `quorders_lower` (the lower bound `vᵀI_nv ≥ c∑_a v_a²∫_{|ω|≤n^{1/d}}m_a²` from the inputs
  `QuPbInputs` of Construction 3: `lem:tv-sum`(d) at the scale `K = ε/h` with the error `ε²` of `lem:quclose`(c),
  the band, the Gram condition of `ass:nlnondeg`/`ass:nlbeta`(ii), and `Q ≥ c∑v_a²∫m_a²`),
  `quorders_mass_high` (`μ_T(|ω| > Mn^{1/d}) ≤ CM^{d-2β₀}n` from `k_T ≤ Cn^{2β₀/d}`, `lem:tr-sigma`(d)),
  `quorders_moment` (`∫ m_β^k dμ_T ≤ C_k n`, dyadic summation `GaussianLean.lintegral_tail_dyadic_le`),
  `quorders_sep` (`c_s n^{-1/d} ≥ n^{-C}`), `quorders_assInfo` (Assumption `ass:info`), and `prop_quorders`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal ComplexConjugate

set_option linter.unusedSectionVars false

namespace MLEJets.Part1Partials

/-! ## `lem:quadleak` (II) -/

section Quadleak

open GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : E → (E → ℝ) → ℝ}
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {χ : E → ℝ} {J : Type*} [Fintype J]
  {cell : J → Set E} {U : J → Measure E} [∀ j, IsProbabilityMeasure (U j)] {vol L M : ℝ}

/-- The admissible `δ_Y(h)` for cells of diameter `≤ ρh`: `∫ min(4, (ρh)²|ω|²) dμ ≥ sup E(Y(x)-Y(y))²`. -/
noncomputable def deltaY (μ : Measure E) (ρ h : ℝ) : ℝ := ∫ ω, min 4 (‖ω‖ ^ 2 * (ρ * h) ^ 2) ∂μ

/-- `e_k² = E|X^T_k - X_k|²` (over field and design) for design (II). -/
noncomputable def ek2II (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E) (U : J → Measure E) (vol : ℝ) (Y : E → (E → ℝ) → ℝ)
    (χ : E → ℝ) (k : E) : ℝ :=
  ∫ ω, ∫ θ, ‖quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi U) ∂(gaussianField μ)

/-- **Named input (rate of `δ_Y`)**, `lem:quadleak`(II), last part of the upper bound: for `f ≤ C(1+|ω|)^{-2β}`,
`δ_Y(h) ≤ ∫ min(4,(ρh)²|ω|²)f ≤ C_δ h^s ℓ_h`, `s = min(2β-d, 2)`, `ℓ_h = {1+log(1/h)}^{1{2β-d=2}}`
("splitting at `|ω| = 1/|x|` gives the bound on `δ_Y`"). -/
def QuadleakDeltaRate (μ : Measure E) (ρ h Cδ s ℓ : ℝ) : Prop := deltaY μ ρ h ≤ Cδ * h ^ s * ℓ

/-- **Named input (lower bound of (II))**, `lem:quadleak`(II), last display: `e_k² ≥ c h^d{min(1,h²|k|²) +
h^{2β-d}}` for `2 ≤ |k| ≤ 1/(2h)` (`vol = h^d`); proof: spectral representation, averaging over the cubes on which
`|χ| ≥ ½ max|χ|`, the sinc inequality `sinc_prod_lower'`, and Assumption A of Castruccio (2026). -/
def QuadleakIILower (ek2 : E → ℝ) (vol h β c : ℝ) : Prop :=
  ∀ k : E, 2 ≤ ‖k‖ → ‖k‖ ≤ 1 / (2 * h) → c * vol * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - Module.finrank ℝ E)) ≤ ek2 k

/-- **`lem:quadleak` (II)** (stratified design: cells of volume `vol = h^d`, diameter `≤ ρh`, `#cells·vol ≤ A`):
(1) `E(E_k | Y) = 0`; (2) `e_k² ≤ C_e h^d{min(1,h²|k|²) + h² + δ_Y(h)}`; (3) the cross-term bound with
`η_N = C_η h^d{h²N² + h² + δ_Y(h)}`; (4) `δ_Y(h) ≤ C_δ h^s ℓ_h`; (5) the lower bound. The constants `C_e`, `C_η`
depend only on `A, L, M, ρ, σ², ‖Γ‖`. Inputs: `QuadleakDeltaRate` for (4), `QuadleakIILower` for (5). -/
theorem lem_quadleak_II (hY : IsContMod μ Y) {h ρ A : ℝ} (hD : DesignII ν χ cell U vol (ρ * h) L M)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hA : Fintype.card J * vol ≤ A)
    {Cδ s ℓ β c : ℝ} (hrate : QuadleakDeltaRate μ ρ h Cδ s ℓ)
    (hlow : QuadleakIILower (ek2II μ ν U vol Y χ) vol h β c) :
    (∀ k ω, ∫ θ, quadCoeffII vol Y χ k ω θ ∂(Measure.pi U) = pathX ν Y χ k ω) ∧
    (∀ k, ek2II μ ν U vol Y χ k ≤
      vol * quadIIConstE A L M ρ (spectralCov μ 0) * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ 2 + deltaY μ ρ h)) ∧
    (∀ (Ks : Finset E) (c : E → ℂ) (G : ℝ), 0 ≤ G →
      (∀ w : E → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathX ν Y χ k ω)‖ ^ 2 ∂(gaussianField μ) ≤
        G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * coeffVar μ ν Y χ k) → ∀ N : ℝ, (∀ k ∈ Ks, ‖k‖ ≤ N) →
      ∫ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * (quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2
          ∂(Measure.pi U) ∂(gaussianField μ) ≤
        vol * quadIIConstEta A L M ρ (spectralCov μ 0) G * (h ^ 2 * N ^ 2 + h ^ 2 + deltaY μ ρ h) *
          ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k) ∧
    deltaY μ ρ h ≤ Cδ * h ^ s * ℓ ∧
    QuadleakIILower (ek2II μ ν U vol Y χ) vol h β c := by
  have hδ0 : 0 ≤ deltaY μ ρ h :=
    integral_nonneg fun ω => le_min (by norm_num) (by positivity)
  have hδ : ∀ x y : E, dist x y ≤ ρ * h → 2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ deltaY μ ρ h :=
    fun x y hxy => delta_le_spectral μ x y hxy
  refine ⟨fun k ω => quadleakII_unbiased hY hD k ω, fun k => by unfold ek2II; exact quadleakII_ek2_order hY hD hL hρ hh hA hδ0 hδ k,
    fun Ks c G hG hΓ N hN => quadleakII_cross_order hY hD hL hA hδ0 hδ Ks c hG hΓ hN, hrate, hlow⟩

end Quadleak

/-! ## `prop:quorders` -/

section Quorders

open GaussianLean.Skeleton.LK

/-- **Inputs of the lower bound of `prop:quorders`** (Construction 3 at `K = ε/h`, `ε ∈ (0, ε₀]`; coordinates
centred at `K`, `Q ε n v = (v'_τ² + v_β²)K^d + ∑_a v_a²b_a(K)²`):
* `pb` — `lem:tv-sum`(d) with `ε_U, d_k ≤ Cε` (`lem:quclose`(c)) and `κ_Uϖ^{-1} ≥ c_χ{1-Cε-o(1)} ≥ κ`:
  `vᵀI_nv ≥ ½κ{(1-η)∫_{ρ≤|ω|≤K}s_v² - (η⁻¹C(τ_R² + ε²) + o(1))Q}` (`SR ε R n v = ∫_{ρ(R)≤|ω|≤K}s_v²`);
* `tau` — `τ_R → 0`; `band` — the band `1 ≤ |ω| ≤ ρ` costs `C_ρ|v|²`;
* `gram` — `ass:nlnondeg` (resp. `ass:nlbeta`(ii)) at the scale `K`: `∫_{1≤|ω|≤K}s_v² ≥ 2c₁Q`;
* `qdiv` — `|v|² = o(Q)`; `qN` — `K ≥ cεn^{1/d}` and the envelopes are powers or logarithms:
  `Q ≥ c∑_a v_a²∫_{|ω|≤n^{1/d}}m_a²` in the original coordinates (`menv n a`). -/
structure QuPbInputs {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (menv : ℕ → Fin q → ℝ)
    (Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ) (SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ) (τ : ℝ → ℝ) (ε₀ : ℝ) : Prop where
  eps0 : 0 < ε₀
  pb : ∃ κ Cq : ℝ, 0 < κ ∧ 0 ≤ Cq ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      κ / 2 * ((1 - η) * SR ε R n v - (η⁻¹ * Cq * (τ R ^ 2 + ε ^ 2) + o n) * Q ε n v) ≤ v ⬝ᵥ (I n *ᵥ v)
  tau : Tendsto τ atTop (𝓝 0)
  band : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ R : ℝ, 1 ≤ R → ∃ Cρ : ℝ, ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
    Sfull ε n v - SR ε R n v ≤ Cρ * ∑ a, v a ^ 2
  gram : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
    2 * c₁ * Q ε n v ≤ Sfull ε n v
  qdiv : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ C : ℝ, ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, C * ∑ a, v a ^ 2 ≤ Q ε n v
  qN : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
    c * ∑ a, v a ^ 2 * menv n a ≤ Q ε n v

/-- **`prop:quorders`, lower bound**: `vᵀI_nv ≥ c∑_a v_a²∫_{|ω|≤n^{1/d}}m_a²` for all `v` and large `n`
("`≥ cQ` for `R` large and `ε` small"). -/
theorem quorders_lower {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {menv : ℕ → Fin q → ℝ}
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (h : QuPbInputs I menv Q Sfull SR τ ε₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * menv n a ≤ v ⬝ᵥ (I n *ᵥ v) := by
  obtain ⟨κ, Cq, hκ, hCq, hpb⟩ := h.pb
  obtain ⟨c₁, hc₁, hgram⟩ := h.gram
  -- choose `ε ≤ ε₀` with `2Cqε² ≤ c₁/8` and `R ≥ 1` with `2Cqτ_R² ≤ c₁/8`
  have hε2 : Tendsto (fun ε : ℝ => 2 * Cq * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * Cq * ε ^ 2) (𝓝 0) (𝓝 (2 * Cq * 0 ^ 2)) :=
      ((continuous_pow 2).const_mul _).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεs, hεle⟩, hεpos⟩ := ((hε2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₁ / 8))).and
    ((eventually_le_nhds h.eps0).filter_mono nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
  have hεpos : (0 : ℝ) < ε := hεpos
  have hτ2 : Tendsto (fun R => 2 * Cq * τ R ^ 2) atTop (𝓝 0) := by
    have := (h.tau.pow 2).const_mul (2 * Cq); simpa using this
  obtain ⟨R, hR1, hRτ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hτ2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₁ / 8)))).exists
  obtain ⟨o, ho, hpbR⟩ := hpb ε hεpos hεle R hR1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cρ, hband⟩ := h.band ε hεpos hεle R hR1
  obtain ⟨cN, hcN, hqN⟩ := h.qN ε hεpos hεle
  set Cρ' := max Cρ 0
  have ho' : ∀ᶠ n in atTop, o n ≤ c₁ / 4 := ho.eventually (ge_mem_nhds (by positivity))
  refine ⟨κ * c₁ * cN / 8, by positivity, ?_⟩
  filter_upwards [hpbR, hband, hgram ε hεpos hεle, hqN, h.qdiv ε hεpos hεle (2 * Cρ' / c₁),
    h.qdiv ε hεpos hεle 0, ho'] with n hpb' hband' hgram' hqN' hbig hq0 hon
  intro v
  set B := Q ε n v
  set V := ∑ a, v a ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by have := hq0 v; simpa using this
  have hBV := hbig v
  have hCρ0 : 0 ≤ Cρ' := le_max_right _ _
  have hCV : Cρ' / 2 * V ≤ c₁ / 4 * B := by
    have : Cρ' / 2 * V = c₁ / 4 * (2 * Cρ' / c₁ * V) := by field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hBV (by positivity)
  have h1 := hpb' v
  have h2 := hband' v
  have h3 := hgram' v
  have hSR : 2 * c₁ * B - Cρ' * V ≤ SR ε R n v := by
    have : Cρ * V ≤ Cρ' * V := mul_le_mul_of_nonneg_right (le_max_left _ _) hV0
    linarith
  have hmain : c₁ / 4 * B ≤ (1 - 1 / 2) * SR ε R n v - ((1 / 2)⁻¹ * Cq * (τ R ^ 2 + ε ^ 2) + o n) * B := by
    have e2 : ((1 / 2 : ℝ)⁻¹ * Cq * (τ R ^ 2 + ε ^ 2)) = 2 * Cq * τ R ^ 2 + 2 * Cq * ε ^ 2 := by ring
    rw [e2]
    have : (2 * Cq * τ R ^ 2 + 2 * Cq * ε ^ 2 + o n) * B ≤ (c₁ / 8 + c₁ / 8 + c₁ / 4) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB0
    nlinarith
  calc κ * c₁ * cN / 8 * ∑ a, v a ^ 2 * menv n a
      = κ / 2 * (c₁ / 4 * (cN * ∑ a, v a ^ 2 * menv n a)) := by ring
    _ ≤ κ / 2 * (c₁ / 4 * B) := by gcongr; exact hqN' v
    _ ≤ κ / 2 * ((1 - 1 / 2) * SR ε R n v - ((1 / 2)⁻¹ * Cq * (τ R ^ 2 + ε ^ 2) + o n) * B) := by gcongr
    _ ≤ v ⬝ᵥ (I n *ᵥ v) := h1

/-- `n^{2β₀/d}(Mn^{1/d})^{d-2β₀} = M^{d-2β₀}n`. -/
lemma quorders_exponent {n M d β₀ : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M) (hd : d ≠ 0) :
    n ^ (2 * β₀ / d) * (M * n ^ (1 / d)) ^ (d - 2 * β₀) = M ^ (d - 2 * β₀) * n := by
  rw [Real.mul_rpow hM (Real.rpow_nonneg hn _), ← Real.rpow_mul hn]
  rw [mul_comm (M ^ _) _, ← mul_assoc, ← Real.rpow_add' hn]
  · rw [show 2 * β₀ / d + 1 / d * (d - 2 * β₀) = 1 by field_simp; ring, Real.rpow_one, mul_comm]
  · rw [show 2 * β₀ / d + 1 / d * (d - 2 * β₀) = 1 by field_simp; ring]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **`prop:quorders`, mass at high frequencies**: if `μ_T ≤ Cₖn^{2β₀/d}f₀` (`k_T ≤ Cn^{2β₀/d}` under the separation,
`lem:tr-sigma`(d)) and `∫_{|ω|>R}f₀ ≤ C_f R^{d-2β₀}` for `R ≥ 1`, then `μ_T(|ω| > Mn^{1/d}) ≤ CₖC_f M^{d-2β₀}n`. -/
theorem quorders_mass_high (μT leb : Measure E) (f₀ : E → ℝ) {n d β₀ Ck Cf : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    (hCk : 0 ≤ Ck)
    (hk : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal (Ck * n ^ (2 * β₀ / d)) * ∫⁻ ω in S, ENNReal.ofReal (f₀ ω) ∂leb)
    (htail : ∀ R : ℝ, 1 ≤ R → ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal (f₀ ω) ∂leb ≤
      ENNReal.ofReal (Cf * R ^ (d - 2 * β₀)))
    {M : ℝ} (hM : 1 ≤ M) :
    μT {ω | M * n ^ (1 / d) < ‖ω‖} ≤ ENNReal.ofReal (Ck * Cf * M ^ (d - 2 * β₀) * n) := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hR : 1 ≤ M * n ^ (1 / d) := by
    have : 1 ≤ n ^ (1 / d) := Real.one_le_rpow hn (by positivity)
    nlinarith
  refine (hk _ (measurableSet_lt measurable_const measurable_norm)).trans ?_
  refine (mul_le_mul_right (htail _ hR) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := quorders_exponent (β₀ := β₀) hn0 (by linarith : (0 : ℝ) ≤ M) hd.ne'
  calc Ck * n ^ (2 * β₀ / d) * (Cf * (M * n ^ (1 / d)) ^ (d - 2 * β₀))
      = Ck * Cf * (n ^ (2 * β₀ / d) * (M * n ^ (1 / d)) ^ (d - 2 * β₀)) := by ring
    _ = Ck * Cf * M ^ (d - 2 * β₀) * n := by rw [this]; ring

/-- The logarithmic envelope of the smoothness score at the scale `n^{1/d}`: `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`. -/
noncomputable def mBeta (n d : ℝ) (ω : E) : ℝ := 1 + |Real.log ((1 + ‖ω‖) * n ^ (-(1 / d)))|

/-- On the shell `2^jn^{1/d} < |ω| ≤ 2^{j+1}n^{1/d}` (`n ≥ 1`), `m_β ≤ 3(j+1)`. -/
lemma mBeta_shell_le {n d : ℝ} (hn : 1 ≤ n) (hd : 0 < d) (j : ℕ) (ω : E)
    (h1 : 2 ^ j * n ^ (1 / d) < ‖ω‖) (h2 : ‖ω‖ ≤ 2 ^ (j + 1) * n ^ (1 / d)) :
    mBeta n d ω ≤ 3 * ((j : ℝ) + 1) := by
  set R := n ^ (1 / d)
  have hR1 : 1 ≤ R := Real.one_le_rpow hn (by positivity)
  have hR0 : 0 < R := by linarith
  have hinv : n ^ (-(1 / d)) = R⁻¹ := by rw [Real.rpow_neg (by linarith)]
  have hpow1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  set x := (1 + ‖ω‖) * n ^ (-(1 / d))
  have hx1 : 1 ≤ x := by
    simp only [x, hinv]; rw [le_mul_inv_iff₀ hR0]; nlinarith
  have hx2 : x ≤ 2 ^ (j + 2) := by
    simp only [x, hinv]; rw [mul_inv_le_iff₀ hR0]
    have : (2 : ℝ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j)]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ (j + 2 : ℕ) := by
    calc Real.log x ≤ Real.log (2 ^ (j + 2)) := Real.log_le_log (by linarith) hx2
      _ = (j + 2 : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (j + 2 : ℕ) * 1 := by
          gcongr; exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      _ = (j + 2 : ℕ) := mul_one _
  have hm : mBeta n d ω = 1 + |Real.log x| := rfl
  rw [hm, abs_of_nonneg hlog0]
  push_cast at hlog
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- **`prop:quorders`, moments**: with `μ_T(|ω| > Mn^{1/d}) ≤ C M^{d-2β₀}n` (`quorders_mass_high`), `2β₀ > d`, and the
low-frequency bound `∫_{|ω|≤n^{1/d}}m_β^k dμ_T ≤ C_low n` (`μ_T ≤ Cλ` there, `lem:gdhs`(b)), `∫ m_β^k dμ_T ≤ C_k n`
with `C_k = C_low + 3^k C Σ_j (j+1)^k 2^{-j(2β₀-d)}`. -/
theorem quorders_moment (μT : Measure E) {n d β₀ C Clow : ℝ} (k : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (hβ : d < 2 * β₀)
    (hC : 0 ≤ C) (hClow : 0 ≤ Clow)
    (hmass : ∀ M : ℝ, 1 ≤ M → μT {ω | M * n ^ (1 / d) < ‖ω‖} ≤ ENNReal.ofReal (C * M ^ (d - 2 * β₀) * n))
    (hlow : ∫⁻ ω in {ω : E | ‖ω‖ ≤ n ^ (1 / d)}, ENNReal.ofReal (mBeta n d ω ^ k) ∂μT ≤ ENNReal.ofReal (Clow * n)) :
    ∫⁻ ω, ENNReal.ofReal (mBeta n d ω ^ k) ∂μT ≤
      ENNReal.ofReal ((Clow + 3 ^ k * C * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * ((2 : ℝ) ^ (d - 2 * β₀)) ^ j) * n) := by
  have hn0 : (0 : ℝ) < n := by linarith
  set R := n ^ (1 / d)
  have hR0 : 0 < R := Real.rpow_pos_of_pos hn0 _
  set r := (2 : ℝ) ^ (d - 2 * β₀)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hS : MeasurableSet {ω : E | ‖ω‖ ≤ R} := measurableSet_le measurable_norm measurable_const
  have hcompl : {ω : E | ‖ω‖ ≤ R}ᶜ = {ω : E | R < ‖ω‖} := by ext; simp
  rw [← lintegral_add_compl _ hS, hcompl]
  have htail := GaussianLean.lintegral_tail_dyadic_le μT (fun ω => ENNReal.ofReal (mBeta n d ω ^ k)) k hR0
    (a := C * n) (b := 3 ^ k) (by positivity) (by positivity) hr0 hr1 (fun j => ?_) (fun j ω h1 h2 => ?_)
  · have hsum : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ k * r ^ j := tsum_nonneg fun j => by positivity
    calc ∫⁻ ω in {ω : E | ‖ω‖ ≤ R}, ENNReal.ofReal (mBeta n d ω ^ k) ∂μT +
          ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal (mBeta n d ω ^ k) ∂μT
        ≤ ENNReal.ofReal (Clow * n) + ENNReal.ofReal (C * n * 3 ^ k * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * r ^ j) :=
          add_le_add hlow htail
      _ ≤ ENNReal.ofReal ((Clow + 3 ^ k * C * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * r ^ j) * n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · have h := hmass (2 ^ j) (one_le_pow₀ (by norm_num))
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have : ((2 : ℝ) ^ j) ^ (d - 2 * β₀) = r ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [this]; ring
  · refine ENNReal.ofReal_le_ofReal ?_
    have hm := mBeta_shell_le hn hd j ω h1 h2
    have hm0 : 0 ≤ mBeta n d ω := by unfold mBeta; positivity
    calc mBeta n d ω ^ k ≤ (3 * ((j : ℝ) + 1)) ^ k := pow_le_pow_left₀ hm0 hm k
      _ = 3 ^ k * ((j : ℝ) + 1) ^ k := mul_pow _ _ _

/-- **`prop:quorders`, separation**: points `c_s n^{-1/d}` apart are `n^{-(1/d+1)}` apart once `n ≥ 1/c_s`. -/
lemma quorders_sep {cs n d s : ℝ} (hcs : 0 < cs) (hn : 1 ≤ n) (hncs : 1 / cs ≤ n)
    (hs : cs * n ^ (-(1 / d)) ≤ s) : n ^ (-(1 / d + 1)) ≤ s := by
  have hn0 : 0 < n := by linarith
  refine le_trans ?_ hs
  rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one, mul_comm]
  have : n⁻¹ ≤ cs := by rw [inv_le_comm₀ hn0 hcs]; simpa using hncs
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn0.le _)

/-- **Assumption `ass:info`** from the lower bound and the Bessel upper bound `I_{aa} ≤ C J_a`
(`gd-lem:bessel`(c) with `lem:gdhs`(d), and the moment bound for `β`): eventually `I_{aa} ≥ cJ_a` for every `a`
and `λ_min(Γ_n) ≥ c/C` for `Γ_n = Δ_nI_nΔ_n`, `Δ_n = diag(I_n)^{-1/2}`. -/
theorem quorders_assInfo {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {J : ℕ → Fin q → ℝ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hJ : ∀ᶠ n in atTop, ∀ a, 0 < J n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * J n a ≤ v ⬝ᵥ (I n *ᵥ v))
    (hdiag : ∀ᶠ n in atTop, ∀ a, I n a a ≤ C * J n a) :
    ∀ᶠ n in atTop, (∀ a, c * J n a ≤ I n a a) ∧ ∀ u : Fin q → ℝ,
      c / C * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) u := by
  filter_upwards [hJ, hlow, hdiag] with n hJn hlown hdiagn
  have hsingle : ∀ a, c * J n a ≤ I n a a := by
    intro a
    have h2 := hlown (Pi.single a 1)
    have hs : ∑ b, (Pi.single a (1 : ℝ) : Fin q → ℝ) b ^ 2 * J n b = J n a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have hq : (Pi.single a (1 : ℝ) : Fin q → ℝ) ⬝ᵥ (I n *ᵥ Pi.single a 1) = I n a a := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hs, hq] at h2; exact h2
  refine ⟨hsingle, fun u => quorders_info hc hC (hJn) (fun v => ?_) hdiagn
    (fun a => lt_of_lt_of_le (mul_pos hc (hJn a)) (hsingle a)) u⟩
  simpa [quad] using hlown v

/-- **`prop:quorders`** (assembled). Data: information matrices `I n`, envelope integrals
`menv n a = ∫_{|ω|≤n^{1/d}}m_a²`, spectral measures of the designs `μT n`, designs `T n`, Lebesgue measure `leb`
and the density `f₀`. Inputs: `QuPbInputs` (Construction 3; first part of `ass:quasi`), `hk` (`k_T ≤ Cₖn^{2β₀/d}`,
`lem:tr-sigma`(d) under the separation), `htail` (tail of `f₀`), `hlowk` (`lem:gdhs`(b) below `n^{1/d}`), `hsep`
(second part of `ass:quasi`) and `hdiag` (`gd-lem:bessel`(c), `lem:gdhs`(d), moment bound). Conclusions:
(1) the lower bound; (2) `μ_T(|ω| > Mn^{1/d}) ≤ CM^{d-2β₀}n`; (3) `∫ m_β^k dμ_T ≤ C_k n` for every `k`;
(4) the points are `n^{-C}` apart; (5) Assumption `ass:info` (diagonal lower bounds, `λ_min(Γ_n) ≥ c`, and the
moment condition `∫ m_β⁴ dμ_T ≤ Cn`). With the smoothness known only (1) and (5) without the moment condition
are needed, and they use only `QuPbInputs` and `hdiag` (`quorders_assInfo`, `quorders_info_known`). -/
theorem prop_quorders {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {menv : ℕ → Fin q → ℝ}
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (hpb : QuPbInputs I menv Q Sfull SR τ ε₀) (hmenv : ∀ᶠ n in atTop, ∀ a, 0 < menv n a)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hdiag : ∀ᶠ n in atTop, ∀ a, I n a a ≤ C₁ * menv n a)
    (μT : ℕ → Measure E) (leb : Measure E) (f₀ : E → ℝ) {d β₀ Ck Cf : ℝ} (hd : 0 < d) (hβ : d < 2 * β₀)
    (hCk : 0 ≤ Ck) (hCf : 0 ≤ Cf)
    (hk : ∀ n : ℕ, 1 ≤ n → ∀ S, MeasurableSet S →
      μT n S ≤ ENNReal.ofReal (Ck * (n : ℝ) ^ (2 * β₀ / d)) * ∫⁻ ω in S, ENNReal.ofReal (f₀ ω) ∂leb)
    (htail : ∀ R : ℝ, 1 ≤ R → ∫⁻ ω in {ω : E | R < ‖ω‖}, ENNReal.ofReal (f₀ ω) ∂leb ≤
      ENNReal.ofReal (Cf * R ^ (d - 2 * β₀)))
    (Clow : ℕ → ℝ) (hClow : ∀ k, 0 ≤ Clow k)
    (hlowk : ∀ (k n : ℕ), 1 ≤ n → ∫⁻ ω in {ω : E | ‖ω‖ ≤ (n : ℝ) ^ (1 / d)},
      ENNReal.ofReal (mBeta n d ω ^ k) ∂(μT n) ≤ ENNReal.ofReal (Clow k * n))
    (T : ℕ → Finset E) {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n x y, x ∈ T n → y ∈ T n → x ≠ y → cs * (n : ℝ) ^ (-(1 / d)) ≤ dist x y) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * menv n a ≤ v ⬝ᵥ (I n *ᵥ v)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, 1 ≤ M →
      μT n {ω | M * (n : ℝ) ^ (1 / d) < ‖ω‖} ≤ ENNReal.ofReal (Ck * Cf * M ^ (d - 2 * β₀) * n)) ∧
    (∀ k : ℕ, ∃ Ckm : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω, ENNReal.ofReal (mBeta n d ω ^ k) ∂(μT n) ≤ ENNReal.ofReal (Ckm * n)) ∧
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x y, x ∈ T n → y ∈ T n → x ≠ y → (n : ℝ) ^ (-C) ≤ dist x y) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ Cm : ℝ, ∀ᶠ n in atTop, (∀ a, c * menv n a ≤ I n a a) ∧ (∀ u : Fin q → ℝ,
      c * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) u) ∧
      ∫⁻ ω, ENNReal.ofReal (mBeta n d ω ^ 4) ∂(μT n) ≤ ENNReal.ofReal (Cm * n)) := by
  obtain ⟨c, hc, hlow⟩ := quorders_lower hpb
  have hmass : ∀ n : ℕ, 1 ≤ n → ∀ M : ℝ, 1 ≤ M →
      μT n {ω | M * (n : ℝ) ^ (1 / d) < ‖ω‖} ≤ ENNReal.ofReal (Ck * Cf * M ^ (d - 2 * β₀) * n) :=
    fun n hn M hM => quorders_mass_high (μT n) leb f₀ (by exact_mod_cast hn) hd hCk (hk n hn) htail hM
  have hmom : ∀ k : ℕ, ∃ Ckm : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω, ENNReal.ofReal (mBeta n d ω ^ k) ∂(μT n) ≤ ENNReal.ofReal (Ckm * n) := fun k =>
    ⟨_, fun n hn => quorders_moment (μT n) k (by exact_mod_cast hn) hd hβ (mul_nonneg hCk hCf) (hClow k)
      (fun M hM => (hmass n hn M hM).trans (le_of_eq (by ring_nf))) (hlowk k n hn)⟩
  refine ⟨⟨c, hc, hlow⟩, hmass, hmom, ⟨1 / d + 1, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈1 / cs⌉₊] with n hn hncs x y hx hy hxy
    exact quorders_sep hcs (by exact_mod_cast hn) ((Nat.le_ceil _).trans (by exact_mod_cast hncs))
      (hsep n x y hx hy hxy)
  · obtain ⟨Cm, hCm⟩ := hmom 4
    refine ⟨min c (c / C₁), lt_min hc (div_pos hc hC₁), Cm, ?_⟩
    filter_upwards [quorders_assInfo hc hC₁ hmenv hlow hdiag, hmenv, eventually_ge_atTop 1] with n hn hJ hn1
    refine ⟨fun a => (mul_le_mul_of_nonneg_right (min_le_left _ _) (hJ a).le).trans (hn.1 a), fun u => ?_,
      hCm n hn1⟩
    have huu : 0 ≤ u ⬝ᵥ u := by simp only [dotProduct]; exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) huu).trans (hn.2 u)

end Quorders

/-! ## `prop:gdconc` -/

section Gdconc

/-- **`prop:gdconc`, bounded differences** (finite-dimensional form of "replacing one point changes `vᵀI_nv` by at
most `3/2 B²`"): with `vᵀI v = ½tr(ΠSΠS)`, the configurations `Q + ee^T` and `Q + e'e'^T` (the common `n-1` points
plus `t`, resp. `t'`; `e`, `e'` the normalised residuals) differ by at most `3/2 B²` when `|Se|, |Se'| ≤ B`. -/
theorem gdconc_replace {m : Type*} [Fintype m] [DecidableEq m] (Q S : Matrix m m ℝ) (e e' : m → ℝ)
    (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q) (hS : Sᵀ = S) (he : e ⬝ᵥ e = 1) (he' : e' ⬝ᵥ e' = 1) {B : ℝ}
    (hB : (S *ᵥ e) ⬝ᵥ (S *ᵥ e) ≤ B ^ 2) (hB' : (S *ᵥ e') ⬝ᵥ (S *ᵥ e') ≤ B ^ 2) :
    |1 / 2 * trace ((Q + vecMulVec e e) * S * (Q + vecMulVec e e) * S) -
      1 / 2 * trace ((Q + vecMulVec e' e') * S * (Q + vecMulVec e' e') * S)| ≤ 3 / 2 * B ^ 2 := by
  have i1 := GaussianLean.trace_rankOne_increment Q S e hQ hQ2 hS
  have i2 := GaussianLean.trace_rankOne_increment Q S e' hQ hQ2 hS
  have b1 := GaussianLean.trace_rankOne_increment_bounds Q S e hQ hQ2 he
  have b2 := GaussianLean.trace_rankOne_increment_bounds Q S e' hQ hQ2 he'
  rw [abs_le]; constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Named input (McDiarmid's inequality)** for `Z_n = f(t_1,…,t_n)`, a function of `n` independent points with
bounded differences `K` (for `vᵀI_nv`, `K = 3/2 B²` by `gdconc_replace`; for the efficient information,
`K = 3/2(B+C)²` once `|c*| ≤ C`, `lem:gdhs`(a),(d)): `P(|Z_n - EZ_n| ≥ t) ≤ 2exp{-2t²/(nK²)}`. -/
def McDiarmidTail (P : Measure Ω) (Z : ℕ → Ω → ℝ) (m : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
    P {ω | t ≤ |Z n ω - m n|} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / (n * K ^ 2))))

/-- Borel–Cantelli step of `prop:gdconc`: a McDiarmid tail with constant `K > 0` and `γ < d/4` give
`n^{-(1-2γ/d)}(Z_n - EZ_n) → 0` almost surely (`t = εn^{1-2γ/d}`, bound `2exp(-cn^{1-4γ/d})`, summable). -/
theorem gdconc_ae (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {m : ℕ → ℝ} {K d γ : ℝ}
    (hK : 0 < K) (hd : 0 < d) (hγd : γ < d / 4) (hMcD : McDiarmidTail P Z m K) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / d)) * (Z n ω - m n)) atTop (𝓝 0) := by
  set a := 1 - 2 * γ / d
  have hp : 0 < 2 * a - 1 := by
    have : 4 * γ / d < 1 := by rw [div_lt_one hd]; linarith
    have e : 2 * a - 1 = 1 - 4 * γ / d := by simp only [a]; ring
    rw [e]; linarith
  clear_value a
  refine AsymptoticStats.ae_tendsto_zero_of_tail_le P _ fun ε hε => ?_
  set c := 2 * ε ^ 2 / K ^ 2
  have hc : 0 < c := by positivity
  refine ⟨fun n => 2 * Real.exp (-(c * (n : ℝ) ^ (2 * a - 1))) + if n = 0 then 1 else 0,
    fun n => by positivity, ((AsymptoticStats.summable_exp_neg_mul_rpow hc hp).mul_left 2).add
      (hasSum_ite_eq 0 (1 : ℝ)).summable, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by simp; positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn0 a
  have hset : {ω | ε ≤ |(n : ℝ) ^ (-a) * (Z n ω - m n)|} = {ω | ε * (n : ℝ) ^ a ≤ |Z n ω - m n|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, Real.rpow_neg hn0.le, abs_inv, abs_of_pos hna, inv_mul_eq_div]
    rw [abs_div, abs_of_pos hna, le_div_iff₀ hna]
  rw [hset]
  refine (hMcD n hn _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : 2 * (ε * (n : ℝ) ^ a) ^ 2 / (n * K ^ 2) = c * (n : ℝ) ^ (2 * a - 1) := by
    have h2 : ((n : ℝ) ^ a) ^ 2 = (n : ℝ) ^ (2 * a - 1) * n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add_one hn0.ne']; congr 1; push_cast; ring
    rw [mul_pow, h2]; simp only [c]; field_simp
  rw [hexp]; dsimp only; rw [ite_eq_right hn.ne']; linarith

/-- **`prop:gdconc`** (assembled). Let `Z_n = vᵀI_nv` (`n` independent uniform points, `|s_v| ≤ B`) and
`Z^eff_n` the efficient information about `θ_j` with `τ` the only other coordinate. Inputs: McDiarmid's inequality
(`McDiarmidTail`, with the bounded-difference constants `3/2 B²` from `gdconc_replace` and `3/2(B+C)²` from
`|c*| ≤ C`). Then (1) `P(|Z_n - EZ_n| ≥ t) ≤ 2exp{-8t²/(9nB⁴)}`; (2) if `γ_j < d/4`,
`n^{-(1-2γ_j/d)}(Z_n - EZ_n) → 0` a.s.; (3) the same for `Z^eff_n`. -/
theorem prop_gdconc (P : Measure Ω) [IsProbabilityMeasure P] {Z Zeff : ℕ → Ω → ℝ} {m meff : ℕ → ℝ}
    {B C d γ : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hd : 0 < d) (hγd : γ < d / 4)
    (hMcD : McDiarmidTail P Z m (3 / 2 * B ^ 2)) (hMcDeff : McDiarmidTail P Zeff meff (3 / 2 * (B + C) ^ 2)) :
    (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      P {ω | t ≤ |Z n ω - m n|} ≤ ENNReal.ofReal (2 * Real.exp (-(8 * t ^ 2 / (9 * n * B ^ 4))))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / d)) * (Z n ω - m n)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / d)) * (Zeff n ω - meff n)) atTop (𝓝 0)) := by
  refine ⟨fun n hn t ht => ?_, gdconc_ae P (by positivity) hd hγd hMcD,
    gdconc_ae P (by positivity) hd hγd hMcDeff⟩
  have h := hMcD n hn t ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rwa [GaussianLean.Skeleton.LK.gdconc_exponent t n B hn0 hB.ne'] at h

end Gdconc

end MLEJets.Part1Partials
