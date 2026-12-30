import GaussianLean.Fourier.ChristoffelPeriodic

/-!
# Alias-summed Christoffel bounds (the scalar core of the matrix Christoffel bound for periodic designs)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "Upper bound" (and `gd-lem:christ`): for a trigonometric
polynomial `φ` with frequencies in `D` and a family of points `ω_q` (the aliases `ω + 2πq/h`, `q ∈ Λ^*`),
`Σ_q f(ω_q)|φ(ω_q)|² ≤ (1+ε)|D|(2π)^{-d}‖φ‖²`, by the Cauchy–Schwarz inequality over `(q, ζ)`, using that the balls
`B(ω_q, R)` are disjoint (so `Σ_q∫_{|ζ|≤R}|φ(ω_q-ζ)|²f(ω_q-ζ) ≤ ‖φ‖²`), and the lattice sum
`Σ_q(1+|ω_q-ξ|)^{-r} ≤ C` for the tail.

General (namespace `GaussianLean.Christoffel`):
* `core_split₂`: `core_split` with separate near and far masses, `F(ω)|p(ω)|² ≤ (√(κXN₁) + √(C_FYN₂))²`.
* `sum_sqrt_add_sq_le`: Minkowski's inequality in `ℓ²` in the form `Σ(√(ca_i)+√(eb_i))² ≤ (√(cA)+√(eB))²`.
* **`core_split_alias`**: the alias-summed split, `Σ_iF(ω_i)|p(ω_i)|² ≤ (√(κX)+√(C_FC_dY))²N` from the summed local
  masses.
* `AliasLocalMass`: the summed local-mass inputs (the disjoint-ball sum and the lattice sum).
* **`christoffel_alias_bound_gen`**, **`christoffel_alias_sharp_gen`**: `gd-lem:christ`(1), (2) summed over a family
  of points (constants depending only on `D`, `C_F`, `M`, `r`, `C_d`, `ε`).
* **`aliasLocalMass_wnorm`**: the summed local masses for `‖p‖²_F = ∫_{ℝ^d}|p|²F` and translates `ω + c_i` with
  `|c_i - c_j| > 2R` (`i ≠ j`) and `Σ_i(1+|y+c_i|)^{-r} ≤ C_d`.
* **`christoffel_alias_sharp`**, **`christoffel_alias_bound`**: the alias-summed Christoffel bounds for
  `‖p‖²_F = ∫|p|²F`, with no remaining input but the separation and the lattice sum.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Complex Set Filter Topology Module
open scoped ENNReal NNReal Real InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`core_split` with separate near and far masses**: under `H1 ≤ N₁` and `H2 ≤ N₂`,
`F(ω)|p(ω)|² ≤ (√(κXN₁) + √(C_FYN₂))²`. -/
theorem core_split₂ (φ p : V → ℂ) (hφ : Continuous φ) (hp : Continuous p) (ω : V)
    (hrep : ∫ ζ, φ ζ * p (ω - ζ) = p ω) (F : V → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    {R r CF M κ X Y N₁ N₂ : ℝ} (hκ0 : 0 ≤ κ) (hCF : 0 ≤ CF) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hX : 0 ≤ X)
    (hY : 0 ≤ Y)
    (hκ : ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ κ * F (ω - ζ))
    (hratio : ∀ ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (H1 : ∫⁻ ζ in Metric.closedBall 0 R, ‖p (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ)) ≤ ENNReal.ofReal N₁)
    (H2 : ∫⁻ ζ, ‖p (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤ ENNReal.ofReal N₂)
    (hXb : ∫⁻ ζ in Metric.closedBall 0 R, ‖φ ζ‖ₑ ^ 2 ≤ ENNReal.ofReal X)
    (hYb : ∫⁻ ζ in (Metric.closedBall 0 R)ᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)) ≤
      ENNReal.ofReal Y) :
    F ω * ‖p ω‖ ^ 2 ≤ (√(κ * X * N₁) + √(CF * Y * N₂)) ^ 2 := by
  have key : ∀ t : ℝ, 0 < t → F ω * ‖p ω‖ ^ 2 ≤ (√(κ * X * (N₁ + t)) + √(CF * Y * N₂)) ^ 2 := by
    intro t ht
    have hNt : 0 < N₁ + t := by linarith
    have h := core_split φ p hφ hp ω hrep F hF hFm (R := R) (r := r) (M := M) (Cd := N₂ / (N₁ + t))
      (N := N₁ + t) hκ0 hCF hNt.le hX hY (div_nonneg hN₂ hNt.le) hκ hratio
      (H1.trans (ENNReal.ofReal_le_ofReal (by linarith))) (by rwa [div_mul_cancel₀ _ hNt.ne']) hXb hYb
    refine h.trans (le_of_eq ?_)
    have e1 : √(κ * X * (N₁ + t)) = √(κ * X) * √(N₁ + t) := Real.sqrt_mul (by positivity) _
    have e2 : √(CF * Y * N₂) = √(CF * (N₂ / (N₁ + t)) * Y) * √(N₁ + t) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [e1, e2, ← add_mul, mul_pow, Real.sq_sqrt hNt.le]
  have hc : Continuous fun t : ℝ => (√(κ * X * (N₁ + t)) + √(CF * Y * N₂)) ^ 2 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (√(κ * X * (N₁ + t)) + √(CF * Y * N₂)) ^ 2) (𝓝[>] 0)
      (𝓝 ((√(κ * X * N₁) + √(CF * Y * N₂)) ^ 2)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => key t ht)

/-- **Minkowski's inequality in `ℓ²`**: `Σ_{i∈S}(√(ca_i)+√(eb_i))² ≤ (√(cA)+√(eB))²` for `Σa ≤ A`, `Σb ≤ B`. -/
lemma sum_sqrt_add_sq_le {ι : Type*} (S : Finset ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {c e A B : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hA : ∑ i ∈ S, a i ≤ A) (hB : ∑ i ∈ S, b i ≤ B) :
    ∑ i ∈ S, (√(c * a i) + √(e * b i)) ^ 2 ≤ (√(c * A) + √(e * B)) ^ 2 := by
  have hA0 : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg fun i _ => ha i
  have hB0 : 0 ≤ ∑ i ∈ S, b i := Finset.sum_nonneg fun i _ => hb i
  have hexp : ∀ i, (√(c * a i) + √(e * b i)) ^ 2 =
      c * a i + e * b i + 2 * √(c * e) * (√(a i) * √(b i)) := by
    intro i
    rw [add_sq, Real.sq_sqrt (mul_nonneg hc (ha i)), Real.sq_sqrt (mul_nonneg he (hb i)),
      Real.sqrt_mul hc, Real.sqrt_mul he, Real.sqrt_mul hc]
    ring
  have hcs := Real.sum_sqrt_mul_sqrt_le S ha hb
  have hce : 0 ≤ √(c * e) := Real.sqrt_nonneg _
  calc ∑ i ∈ S, (√(c * a i) + √(e * b i)) ^ 2
      = c * ∑ i ∈ S, a i + e * ∑ i ∈ S, b i + 2 * √(c * e) * ∑ i ∈ S, √(a i) * √(b i) := by
        simp only [hexp, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ c * A + e * B + 2 * √(c * e) * (√A * √B) := by
        gcongr
        exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))
    _ = (√(c * A) + √(e * B)) ^ 2 := by
        have hA' : 0 ≤ A := hA0.trans hA
        have hB' : 0 ≤ B := hB0.trans hB
        rw [add_sq, Real.sq_sqrt (mul_nonneg hc hA'), Real.sq_sqrt (mul_nonneg he hB'),
          Real.sqrt_mul hc, Real.sqrt_mul he, Real.sqrt_mul hc]
        ring

/-- **The alias-summed weighted Cauchy–Schwarz split**: if `φ` reproduces `p` at every `ω_i`, `F(ω_i) ≤ κF(ω_i-ζ)`
for `|ζ| ≤ R` and the ratio bound hold for every `i`, and the summed local masses satisfy
`Σ_i∫_{|ζ|≤R}|p(ω_i-ζ)|²F(ω_i-ζ) ≤ N` and `Σ_i∫|p(ω_i-ζ)|²F(ω_i-ζ)(1+|ζ|)^{-r} ≤ C_dN`, then
`Σ_iF(ω_i)|p(ω_i)|² ≤ (√(κX)+√(C_FC_dY))²N` (and the series converges). -/
theorem core_split_alias {ι : Type*} (φ p : V → ℂ) (hφ : Continuous φ) (hp : Continuous p) (ω : ι → V)
    (hrep : ∀ i, ∫ ζ, φ ζ * p (ω i - ζ) = p (ω i)) (F : V → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    {R r CF M κ X Y Cd N : ℝ} (hκ0 : 0 ≤ κ) (hCF : 0 ≤ CF) (hN : 0 ≤ N) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hCd : 0 ≤ Cd)
    (hκ : ∀ i ζ, ‖ζ‖ ≤ R → F (ω i) ≤ κ * F (ω i - ζ))
    (hratio : ∀ i ζ, F (ω i) ≤ CF * (1 + ‖ζ‖) ^ M * F (ω i - ζ))
    (H1 : ∑' i, ∫⁻ ζ in Metric.closedBall 0 R, ‖p (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ)) ≤
      ENNReal.ofReal N)
    (H2 : ∑' i, ∫⁻ ζ, ‖p (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤
      ENNReal.ofReal (Cd * N))
    (hXb : ∫⁻ ζ in Metric.closedBall 0 R, ‖φ ζ‖ₑ ^ 2 ≤ ENNReal.ofReal X)
    (hYb : ∫⁻ ζ in (Metric.closedBall 0 R)ᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)) ≤
      ENNReal.ofReal Y) :
    Summable (fun i => F (ω i) * ‖p (ω i)‖ ^ 2) ∧
      ∑' i, F (ω i) * ‖p (ω i)‖ ^ 2 ≤ (√(κ * X) + √(CF * Cd * Y)) ^ 2 * N := by
  set m : ι → ℝ≥0∞ := fun i =>
    ∫⁻ ζ in Metric.closedBall 0 R, ‖p (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ))
  set n : ι → ℝ≥0∞ := fun i =>
    ∫⁻ ζ, ‖p (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ) * (1 + ‖ζ‖) ^ (-r))
  have hmf : ∀ i, m i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_tsum _ i).trans H1)
  have hnf : ∀ i, n i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_tsum _ i).trans H2)
  have hterm : ∀ i, F (ω i) * ‖p (ω i)‖ ^ 2 ≤
      (√(κ * X * (m i).toReal) + √(CF * Y * (n i).toReal)) ^ 2 := fun i =>
    core_split₂ φ p hφ hp (ω i) (hrep i) F hF hFm hκ0 hCF ENNReal.toReal_nonneg ENNReal.toReal_nonneg hX hY
      (hκ i) (hratio i) (by rw [ENNReal.ofReal_toReal (hmf i)]) (by rw [ENNReal.ofReal_toReal (hnf i)]) hXb hYb
  have hsum : ∀ S : Finset ι, ∑ i ∈ S, F (ω i) * ‖p (ω i)‖ ^ 2 ≤
      (√(κ * X) + √(CF * Cd * Y)) ^ 2 * N := by
    intro S
    have hA : ∑ i ∈ S, (m i).toReal ≤ N := by
      rw [← ENNReal.toReal_sum fun i _ => hmf i]
      exact ENNReal.toReal_le_of_le_ofReal hN ((sum_le_tsum S).trans H1)
    have hB : ∑ i ∈ S, (n i).toReal ≤ Cd * N := by
      rw [← ENNReal.toReal_sum fun i _ => hnf i]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCd hN) ((sum_le_tsum S).trans H2)
    calc ∑ i ∈ S, F (ω i) * ‖p (ω i)‖ ^ 2
        ≤ ∑ i ∈ S, (√(κ * X * (m i).toReal) + √(CF * Y * (n i).toReal)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ (√(κ * X * N) + √(CF * Y * (Cd * N))) ^ 2 :=
          sum_sqrt_add_sq_le S (fun i => ENNReal.toReal_nonneg) (fun i => ENNReal.toReal_nonneg)
            (mul_nonneg hκ0 hX) (mul_nonneg hCF hY) hA hB
      _ = (√(κ * X) + √(CF * Cd * Y)) ^ 2 * N := by
          rw [show CF * Y * (Cd * N) = CF * Cd * Y * N by ring, Real.sqrt_mul (mul_nonneg hκ0 hX),
            Real.sqrt_mul (by positivity : 0 ≤ CF * Cd * Y), ← add_mul, mul_pow, Real.sq_sqrt hN]
  have h0 : 0 ≤ fun i => F (ω i) * ‖p (ω i)‖ ^ 2 := fun i => mul_nonneg (hF _).le (sq_nonneg _)
  exact ⟨summable_of_sum_le h0 hsum, Real.tsum_le_of_sum_le h0 hsum⟩

/-- **Summed local-mass inputs** for the weight `F`, frequencies `T`, squared norm `nrm` and a family of points
`ω_i`: `Σ_i∫_{|ζ|≤R}|p(ω_i-ζ)|²F(ω_i-ζ) ≤ ‖p‖²` and `Σ_i∫|p(ω_i-ζ)|²F(ω_i-ζ)(1+|ζ|)^{-r} ≤ C_d‖p‖²`. -/
def AliasLocalMass {ι : Type*} (F : V → ℝ) (T : Finset V) (nrm : (V → ℂ) → ℝ≥0∞) (R r Cd : ℝ) (ω : ι → V) :
    Prop :=
  ∀ a : V → ℂ,
    ∑' i, ∫⁻ ζ in Metric.closedBall 0 R, ‖trigPoly T a (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ)) ≤
      nrm (trigPoly T a) ∧
    ∑' i, ∫⁻ ζ, ‖trigPoly T a (ω i - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω i - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤
      ENNReal.ofReal Cd * nrm (trigPoly T a)

/-- **`gd-lem:christ`(1) summed over a family of points.** `C₀` depends only on `D`, `C_F`, `M`, `r`, `C_d`. -/
theorem christoffel_alias_bound_gen {D : Set V} (hD : Bornology.IsBounded D) (CF M r Cd : ℝ) (hCF : 0 ≤ CF)
    (hCd : 0 ≤ Cd) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ nrm : (V → ℂ) → ℝ≥0∞, ∀ {ι : Type} (ω : ι → V),
      AliasLocalMass F T nrm 0 r Cd ω →
      ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N → nrm (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun i => F (ω i) * ‖trigPoly T a (ω i)‖ ^ 2) ∧
        ∑' i, F (ω i) * ‖trigPoly T a (ω i)‖ ^ 2 ≤ C₀ * N := by
  obtain ⟨K⟩ := exists_christoffelKernel hD one_pos
  set A := ((2 * π) ^ finrank ℝ V)⁻¹ * ((volume (closure D)).toReal + 1)
  have hA : 0 ≤ A := by positivity
  set Y := (∫⁻ ζ, ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r))).toReal
  refine ⟨(√(1 * A) + √(CF * Cd * Y)) ^ 2, by positivity,
    fun F hF hFm hratio T hT nrm ι ω hL a N hN0 hN => ?_⟩
  obtain ⟨H1, H2⟩ := hL a
  refine core_split_alias K.φ _ K.cont (continuous_trigPoly T a) ω (fun i => K.reproduce hT a (ω i)) F hF hFm
    zero_le_one hCF hN0 hA ENNReal.toReal_nonneg hCd (fun i ζ hζ => ?_) (fun i => hratio (ω i)) (H1.trans hN)
    (H2.trans ?_) ((setLIntegral_le_lintegral _ _).trans K.l2) ?_
  · rw [norm_le_zero_iff.1 hζ, sub_zero, one_mul]
  · rw [ENNReal.ofReal_mul hCd]; gcongr
  · rw [ENNReal.ofReal_toReal (K.lintegral_weight_lt_top _).ne]
    exact setLIntegral_le_lintegral _ _

/-- **`gd-lem:christ`(2) summed over a family of points**: for bounded `D` with `|D̄| > 0` and `ε > 0` there are
`R ≥ 0`, `η > 0` (depending only on `ε`, `C_F`, `M`, `r`, `C_d`, `D`) such that, whenever `F(ω_i) ≤ (1+η)F(ω_i-ζ)` for
every `i` and `|ζ| ≤ R`, and the summed local masses hold at radius `R`,
`Σ_iF(ω_i)|p(ω_i)|² ≤ (1+ε)|D̄|(2π)^{-d}‖p‖²`. -/
theorem christoffel_alias_sharp_gen {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M r Cd : ℝ) (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) :
    ∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ nrm : (V → ℂ) → ℝ≥0∞, ∀ {ι : Type} (ω : ι → V),
      AliasLocalMass F T nrm R r Cd ω →
      (∀ i ζ, ‖ζ‖ ≤ R → F (ω i) ≤ (1 + η) * F (ω i - ζ)) →
      ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N → nrm (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun i => F (ω i) * ‖trigPoly T a (ω i)‖ ^ 2) ∧
      ∑' i, F (ω i) * ‖trigPoly T a (ω i)‖ ^ 2 ≤
        (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) * N := by
  intro ε hε
  set e := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  set A₀ := (volume (closure D)).toReal
  set a := ((2 * π) ^ finrank ℝ V)⁻¹ with haDef
  have ha : 0 < a := by positivity
  obtain ⟨K⟩ := exists_christoffelKernel hD (η := e * A₀ / 8) (by positivity)
  set δ := e ^ 2 * a * A₀ / (16 * ((CF + 1) * (Cd + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR0, hR⟩ := exists_tail_le (g := fun ζ => ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)))
    ((K.cont.measurable.eNorm.pow_const 2).mul (by fun_prop)) (K.lintegral_weight_lt_top _).ne
    (ENNReal.ofReal_pos.2 hδ)
  refine ⟨R, e / 8, hR0, by positivity, fun F hF hFm hratio T hT nrm ι ω hL hκ a' N hN0 hN => ?_⟩
  obtain ⟨H1, H2⟩ := hL a'
  have hc := core_split_alias K.φ _ K.cont (continuous_trigPoly T a') ω (fun i => K.reproduce hT a' (ω i)) F hF
    hFm (by positivity : (0 : ℝ) ≤ 1 + e / 8) hCF hN0 (by positivity) hδ.le hCd hκ (fun i => hratio (ω i))
    (H1.trans hN) (H2.trans (by rw [ENNReal.ofReal_mul hCd]; gcongr))
    ((setLIntegral_le_lintegral _ _).trans K.l2) hR
  refine ⟨hc.1, hc.2.trans ?_⟩
  have hp := sharp_param ha hD0 he0 (min_le_right _ _) (min_le_left _ _) hCF hCd
    (show δ = e ^ 2 * a * A₀ / (16 * ((CF + 1) * (Cd + 1))) from rfl)
  refine (mul_le_mul_of_nonneg_right hp hN0).trans_eq ?_
  rw [haDef, div_eq_mul_inv]; ring

/-- Change of variables: `∫G(ω-ζ)w(ω-ζ)dζ = ∫Gw`. -/
lemma lintegral_sub_left_mul (G w : V → ℝ≥0∞) (ω : V) :
    ∫⁻ ζ, G (ω - ζ) * w (ω - ζ) = ∫⁻ x, G x * w x :=
  lintegral_sub_left_eq_self (fun x => G x * w x) ω

/-- Closed balls of radius `R` around points more than `2R` apart are disjoint: the indicator sum is at most `1`. -/
lemma tsum_indicator_ball_sep_le_one {ι : Type*} (c : ι → V) {R : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * R < ‖c i - c j‖) (x : V) :
    ∑' i, (Metric.closedBall (c i) R).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := by
  by_cases hex : ∃ i₀, x ∈ Metric.closedBall (c i₀) R
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [tsum_eq_single i₀]
    · exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · intro i hi
      refine indicator_of_notMem (fun hmem => ?_) _
      have h1 := hsep i i₀ hi
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem hi₀
      have : c i - c i₀ = (x - c i₀) - (x - c i) := by abel
      have h2 : ‖c i - c i₀‖ ≤ 2 * R := by
        rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
      linarith
  · push Not at hex
    simp [indicator_of_notMem (hex _)]

/-- **The summed local masses for `‖p‖²_F = ∫_{ℝ^d}|p|²F`** at the translates `ω + c_i`: the disjoint-ball sum (for
`|c_i - c_j| > 2R`, `i ≠ j`) and the lattice sum (for `Σ_i(1+|y+c_i|)^{-r} ≤ C_d`, every `y`). -/
theorem aliasLocalMass_wnorm {ι : Type*} [Countable ι] {F : V → ℝ} (hFm : Measurable F) (T : Finset V)
    (c : ι → V) {R r Cd : ℝ} (hsep : ∀ i j, i ≠ j → 2 * R < ‖c i - c j‖)
    (hlat : ∀ y : V, ∑' i, ENNReal.ofReal ((1 + ‖y + c i‖) ^ (-r)) ≤ ENNReal.ofReal Cd) (ω : V) :
    AliasLocalMass F T (wnorm F) R r Cd (fun i => ω + c i) := by
  intro a
  set G : V → ℝ≥0∞ := fun x => ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (F x)
  have hGm : Measurable G :=
    ((continuous_trigPoly T a).eNorm.measurable.pow_const 2).mul (ENNReal.measurable_ofReal.comp hFm)
  have hnrm : wnorm F (trigPoly T a) = ∫⁻ x, G x := rfl
  constructor
  · set w : ι → V → ℝ≥0∞ := fun i => (Metric.closedBall (ω + c i) R).indicator fun _ => 1
    have hw : ∀ i, Measurable (w i) := fun i => measurable_const.indicator measurableSet_closedBall
    have hi : ∀ i, ∫⁻ ζ in Metric.closedBall 0 R, ‖trigPoly T a (ω + c i - ζ)‖ₑ ^ 2 *
        ENNReal.ofReal (F (ω + c i - ζ)) = ∫⁻ x, G x * w i x := by
      intro i
      rw [← lintegral_sub_left_mul G (w i) (ω + c i), ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun ζ => ?_
      have hiff : ω + c i - ζ ∈ Metric.closedBall (ω + c i) R ↔ ζ ∈ Metric.closedBall (0 : V) R := by
        simp [Metric.mem_closedBall, dist_eq_norm]
      by_cases hζ : ζ ∈ Metric.closedBall (0 : V) R
      · simp [w, indicator_of_mem hζ, indicator_of_mem (hiff.2 hζ), G]
      · simp [w, indicator_of_notMem hζ, indicator_of_notMem (fun h' => hζ (hiff.1 h'))]
    simp_rw [hi]
    rw [← lintegral_tsum (f := fun i x => G x * w i x) fun i => (hGm.mul (hw i)).aemeasurable, hnrm]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_left]
    calc G x * ∑' i, w i x ≤ G x * 1 := by
          gcongr
          exact tsum_indicator_ball_sep_le_one (fun i => ω + c i) (fun i j hij => by
            simpa [add_sub_add_left_eq_sub] using hsep i j hij) x
      _ = G x := mul_one _
  · set w : ι → V → ℝ≥0∞ := fun i x => ENNReal.ofReal ((1 + ‖ω + c i - x‖) ^ (-r))
    have hw : ∀ i, Measurable (w i) := fun i => ENNReal.measurable_ofReal.comp (by fun_prop)
    have hi : ∀ i, ∫⁻ ζ, ‖trigPoly T a (ω + c i - ζ)‖ₑ ^ 2 *
        ENNReal.ofReal (F (ω + c i - ζ) * (1 + ‖ζ‖) ^ (-r)) = ∫⁻ x, G x * w i x := by
      intro i
      rw [← lintegral_sub_left_mul G (w i) (ω + c i)]
      refine lintegral_congr fun ζ => ?_
      simp only [G, w, sub_sub_cancel]
      rw [ENNReal.ofReal_mul' (by positivity), mul_assoc]
    simp_rw [hi]
    rw [← lintegral_tsum (f := fun i x => G x * w i x) fun i => (hGm.mul (hw i)).aemeasurable, hnrm, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_left, mul_comm]
    gcongr
    refine le_of_eq_of_le (tsum_congr fun i => ?_) (hlat (ω - x))
    simp only [w]
    congr 3
    abel_nf

/-- **The alias-summed sharp Christoffel bound for `‖p‖²_F = ∫|p|²F`**: for bounded `D` with `|D̄| > 0`, `ε > 0`, there
are `R ≥ 0`, `η > 0` (depending only on `ε`, `C_F`, `M`, `r`, `C_d`, `D`) such that for every family of translates
`c_i` (countable index) more than `2R` apart with `Σ_i(1+|y+c_i|)^{-r} ≤ C_d`, every `ω` with
`F(ω+c_i) ≤ (1+η)F(ω+c_i-ζ)` (`|ζ| ≤ R`, every `i`), and every `p` with frequencies in `D`, `∫|p|²F ≤ N`:
`Σ_iF(ω+c_i)|p(ω+c_i)|² ≤ (1+ε)|D̄|(2π)^{-d}N`. -/
theorem christoffel_alias_sharp {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M r Cd : ℝ) (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) :
    ∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ {ι : Type} [Countable ι] (c : ι → V),
      (∀ i j, i ≠ j → 2 * R < ‖c i - c j‖) →
      (∀ y : V, ∑' i, ENNReal.ofReal ((1 + ‖y + c i‖) ^ (-r)) ≤ ENNReal.ofReal Cd) →
      ∀ ω : V, (∀ i ζ, ‖ζ‖ ≤ R → F (ω + c i) ≤ (1 + η) * F (ω + c i - ζ)) →
      ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N → wnorm F (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun i => F (ω + c i) * ‖trigPoly T a (ω + c i)‖ ^ 2) ∧
      ∑' i, F (ω + c i) * ‖trigPoly T a (ω + c i)‖ ^ 2 ≤
        (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) * N := by
  intro ε hε
  obtain ⟨R, η, hR, hη, h⟩ := christoffel_alias_sharp_gen hD hD0 CF M r Cd hCF hCd ε hε
  refine ⟨R, η, hR, hη, fun F hF hFm hratio T hT ι _ c hsep hlat ω hκ a N hN0 hN => ?_⟩
  exact h F hF hFm hratio T hT (wnorm F) (fun i => ω + c i) (aliasLocalMass_wnorm hFm T c hsep hlat ω) hκ a N
    hN0 hN

/-- **The alias-summed Christoffel bound for `‖p‖²_F = ∫|p|²F`** at every `ω` (`K_T ≤ CG_h⁻¹` everywhere): for
distinct translates `c_i` with `Σ_i(1+|y+c_i|)^{-r} ≤ C_d`, `Σ_iF(ω+c_i)|p(ω+c_i)|² ≤ C₀N`, `C₀` depending only on
`D`, `C_F`, `M`, `r`, `C_d`. -/
theorem christoffel_alias_bound {D : Set V} (hD : Bornology.IsBounded D) (CF M r Cd : ℝ) (hCF : 0 ≤ CF)
    (hCd : 0 ≤ Cd) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ {ι : Type} [Countable ι] (c : ι → V),
      (∀ i j, i ≠ j → 0 < ‖c i - c j‖) →
      (∀ y : V, ∑' i, ENNReal.ofReal ((1 + ‖y + c i‖) ^ (-r)) ≤ ENNReal.ofReal Cd) →
      ∀ (ω : V) (a : V → ℂ) (N : ℝ), 0 ≤ N → wnorm F (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun i => F (ω + c i) * ‖trigPoly T a (ω + c i)‖ ^ 2) ∧
      ∑' i, F (ω + c i) * ‖trigPoly T a (ω + c i)‖ ^ 2 ≤ C₀ * N := by
  obtain ⟨C₀, hC₀, h⟩ := christoffel_alias_bound_gen hD CF M r Cd hCF hCd
  refine ⟨C₀, hC₀, fun F hF hFm hratio T hT ι _ c hsep hlat ω a N hN0 hN => ?_⟩
  exact h F hF hFm hratio T hT (wnorm F) (fun i => ω + c i)
    (aliasLocalMass_wnorm hFm T c (R := 0) (fun i j hij => by simpa using hsep i j hij) hlat ω) a N hN0 hN

end GaussianLean.Christoffel
