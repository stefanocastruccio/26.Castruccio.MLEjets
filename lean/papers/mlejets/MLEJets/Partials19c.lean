import GaussianLean.Traces.DesignRates
import GaussianLean.Traces.GramBessel
import MLEJets.SecondOrder

/-!
# Round 19c: `gd-cor:rates`, `gd-thm:bound`(a), `prop:secondlimit` Steps 2–3

Paper-specific layer (Part 1: `notes/design/design_bound.tex`; Part 2: `supp/part2.tex`, `prop:secondlimit`).

**Design objects.** A design is `x : Fin n → V` (distinct points of `D`), `Σ = specCov x f`, `∂_vΣ = specCov x (s_v f)`
(`(∫ e^{i⟨ω,t-u⟩} s_v f)_{tu}`, real since `f`, `s_v` are even; `∂_vΣ_{tu}` is this integral by dominated convergence,
`gd-lem:bessel`), `vᵀI_Tv = ½tr(Σ⁻¹∂_vΣΣ⁻¹∂_vΣ)` (`designInfo`), and `μ_T = k_T f λ` with `k_T = e*Σ⁻¹e` (`gramDens`).

* `gd_thm_bound_a`: `gd-thm:bound`(a): `vᵀI_Tv ≤ ½∫s_v² dμ_T`, `μ_T(ℝ^d) = n`, equality `nc²/2` for `s_v ≡ c`. Named
  input: `Σ` invertible (the `e_t` are linearly independent in `L²(f)`, used only for the mass and the equality case).
* `gd_cor_rates_a`, `gd_cor_rates_b`, `gd_cor_rates_b_sharp`, `gd_cor_rates_c`: `gd-cor:rates`(a)–(c), uniformly over
  designs of `n` distinct points of `D`, from `ass:f`(i)–(iii) and the named inputs `Σ` invertible and the lower half of
  eq:christoffel `e*Σ⁻¹e ≤ sup{|p|²/‖p‖²_f}` (`k_T f ≤ christDens`).
* `P2_secondlimit_piD`, `P2_secondlimit_A`, `P2_prop_secondlimit_steps`: `prop:secondlimit`, the bound
  `|Π_D(ω,ω) - c_D| ≤ C|ω|^{-1/4}` (from the uniform Step 2 bound and the pointwise limits of Step 1), Step 3
  (`A_h → A_D`, finite, by dominated convergence), and the assembly with `limA` replaced by Steps 1–3.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Partials19c

open MeasureTheory Set Module Metric Filter GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real

section Design

open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- `vᵀI_Tv = ½tr(Σ⁻¹∂_vΣΣ⁻¹∂_vΣ)` for the design `x`, spectral density `f` and score `s = s_v`. -/
def designInfo {n : ℕ} (x : Fin n → V) (f s : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω) * (specCov volume x f)⁻¹ *
    specCov volume x (fun ω => s ω * f ω)).trace

/-- **`gd-thm:bound`(a)**: `vᵀI_Tv ≤ ½∫ s_v² dμ_T` (every direction `v`, i.e. `I_T ⪯ ½∫ssᵀdμ_T`), `μ_T(ℝ^d) = n`, and
`vᵀI_Tv = ½∫s_v²dμ_T = nc²/2` when `s_v ≡ c`. -/
theorem gd_thm_bound_a {n : ℕ} (x : Fin n → V) {f s : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hsf : Integrable (fun ω => s ω * f ω)) (hssf : Integrable (fun ω => s ω ^ 2 * f ω))
    (hdet : IsUnit (specCov volume x f).det) :
    designInfo x f s ≤ (1 / 2 : ℝ) * ∫ ω, s ω ^ 2 * gramDens volume x f ω ∧
      ∫ ω, gramDens volume x f ω = n ∧
      ∀ c : ℝ, designInfo x f (fun _ => c) = n * c ^ 2 / 2 ∧
        (1 / 2 : ℝ) * ∫ ω, c ^ 2 * gramDens volume x f ω = n * c ^ 2 / 2 :=
  ⟨info_le_half_integral_gramDens x hf0 hf hsf hssf, integral_gramDens x hf hdet,
    fun c => info_eq_of_const x hf hdet c⟩

/-- Assumptions of `gd-cor:rates` used below: `ass:f`(i)–(iii) for `f` and the score `s = s_v`, and the named inputs
(for every design of distinct points of `D`) `Σ` invertible and `k_T f ≤ christDens` (eq:christoffel, lower half). -/
structure RatesHyp (D : Set V) (f s : V → ℝ) (CF M : ℝ) : Prop where
  bdd : Bornology.IsBounded D
  vol : 0 < (volume (closure D)).toReal
  hCF : 0 ≤ CF
  pos : ∀ x, 0 < f x
  fm : Measurable f
  sm : Measurable s
  ratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ M * f (ω - ζ)
  slow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ)
  fi : Integrable f
  sfi : Integrable fun ω => s ω * f ω
  ssfi : Integrable fun ω => s ω ^ 2 * f ω
  /-- `∫_{|ω|<1} s_v² < ∞` (from `ass:f`(i),(iii)). -/
  low : ∫⁻ ω in {ω : V | ‖ω‖ < 1}, ENNReal.ofReal (s ω ^ 2) ≠ ∞
  /-- Named input: `Σ` is positive definite (the `e_t`, `t ∈ T`, are linearly independent in `L²(f)`). -/
  det : ∀ {n : ℕ} (x : Fin n → V), Function.Injective x → (∀ j, x j ∈ D) → IsUnit (specCov volume x f).det
  /-- Named input (eq:christoffel, `e*Σ⁻¹e ≤ sup{|p(ω)|²/‖p‖²_f}`): `k_T f ≤ christDens`. -/
  christ : ∀ {n : ℕ} (x : Fin n → V), Function.Injective x → (∀ j, x j ∈ D) →
    ∀ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ christDens f (Finset.univ.image x) ω

/-- The measure-form inputs of `DesignRates` for a design. -/
lemma RatesHyp.design {D : Set V} {f s : V → ℝ} {CF M : ℝ} (H : RatesHyp D f s CF M) {n : ℕ} (x : Fin n → V)
    (hx : Function.Injective x) (hxD : ∀ j, x j ∈ D) :
    (∀ t ∈ Finset.univ.image x, t ∈ D) ∧ Measurable (fun ω => ENNReal.ofReal (gramDens volume x f ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (gramDens volume x f ω) ≤ ENNReal.ofReal n ∧
      ENNReal.ofReal (designInfo x f s) ≤
        2⁻¹ * ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) := by
  refine ⟨fun t ht => ?_, ENNReal.measurable_ofReal.comp (measurable_gramDens x H.fm), ?_,
    info_le_lintegral_gramDens x (fun ω => (H.pos ω).le) H.fm H.sm H.fi H.sfi H.ssfi⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD j
  · rw [lintegral_gramDens x (fun ω => (H.pos ω).le) H.fm H.fi (H.det x hx hxD), ENNReal.ofReal_natCast]

lemma le_half_of_ofReal {a b : ℝ} {X : ℝ≥0∞} (hb : 0 ≤ b) (h1 : ENNReal.ofReal a ≤ 2⁻¹ * X)
    (h2 : X ≤ ENNReal.ofReal b) : a ≤ b / 2 := by
  have h : ENNReal.ofReal a ≤ ENNReal.ofReal (b / 2) := by
    refine h1.trans ((by gcongr : 2⁻¹ * X ≤ 2⁻¹ * ENNReal.ofReal b).trans (le_of_eq ?_))
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma sq_le_of {s : V → ℝ} {A γ : ℝ} {ρ : ℝ} (h : ∀ ω : V, ρ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∀ ω : V, ρ ≤ ‖ω‖ → ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (A * ‖ω‖ ^ (-2 * γ)) :=
  fun ω hω => ENNReal.ofReal_le_ofReal (h ω hω)

/-- **`gd-cor:rates`(a)**: for `s_v² ≤ A|ω|^{-2γ}` (`|ω| ≥ 1`) with `γ > d/2`, `vᵀI_Tv ≤ C` for every design. -/
theorem gd_cor_rates_a {D : Set V} {f s : V → ℝ} {CF M : ℝ} (H : RatesHyp D f s CF M) {A γ : ℝ} (hA : 0 ≤ A)
    (hγ : (finrank ℝ V : ℝ) < 2 * γ) (hs : ∀ ω : V, 1 ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → V), Function.Injective x → (∀ j, x j ∈ D) → designInfo x f s ≤ C := by
  obtain ⟨C, hC⟩ := design_rate_gt H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ
    (ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)) (sq_le_of hs) H.low
  refine ⟨|C| / 2, fun x hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, hI⟩ := H.design x hx hxD
  exact le_half_of_ofReal (abs_nonneg C) hI ((hC _ hT _ (Nat.cast_nonneg _) _ hkm (H.christ x hx hxD) hmass).trans
    (ENNReal.ofReal_le_ofReal (le_abs_self C)))

/-- **`gd-cor:rates`(b), rate**: for `0 ≤ γ < d/2`, `vᵀI_Tv ≤ C n^{1-2γ/d}` for every design of `n ≥ 1` points. -/
theorem gd_cor_rates_b {D : Set V} {f s : V → ℝ} {CF M : ℝ} (H : RatesHyp D f s CF M) {A γ : ℝ} (hA : 0 ≤ A)
    (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ V) (hs : ∀ ω : V, 1 ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) :
    ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → V), 1 ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ C * (n : ℝ) ^ (1 - 2 * γ / finrank ℝ V) := by
  obtain ⟨C, hC⟩ := design_rate_lt H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ0 hγ
    (ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)) (sq_le_of hs) H.low
  refine ⟨|C| / 2, fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, hI⟩ := H.design x hx hxD
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) ^ (1 - 2 * γ / finrank ℝ V) := by positivity
  have := le_half_of_ofReal (mul_nonneg (abs_nonneg C) hp) hI
    ((hC _ hT _ hn1 _ hkm (H.christ x hx hxD) hmass).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hp)))
  linarith

/-- **`gd-cor:rates`(b), sharp constant**: if moreover `s_v² ≤ (A+η)|ω|^{-2γ}` far out for every `η > 0` (e.g.
`|ω|^{2γ}s_v² → A`), then `limsup_n sup_T vᵀI_Tv/n^{1-2γ/d} ≤ |D|A|S^{d-1}|/{2(2π)^d(d-2γ)}((2π)^d/(|D||B₁|))^{1-2γ/d}`,
written with `|S^{d-1}| = d|B₁|` and `|D̄|` for `|D|`: every `K'` above the constant bounds `vᵀI_Tv/n^{1-2γ/d}` for all
large `n`. -/
theorem gd_cor_rates_b_sharp {D : Set V} {f s : V → ℝ} {CF M : ℝ} (H : RatesHyp D f s CF M) {A A₁ γ : ℝ}
    (hA : 0 ≤ A) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ V)
    (hs : ∀ ω : V, 1 ≤ ‖ω‖ → s ω ^ 2 ≤ A₁ * ‖ω‖ ^ (-2 * γ))
    (hsη : ∀ η > 0, ∃ ρ₁ : ℝ, ∀ ω : V, ρ₁ ≤ ‖ω‖ → s ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-2 * γ)) (K' : ℝ)
    (hK' : (volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
        (2 * (2 * π) ^ finrank ℝ V * ((finrank ℝ V : ℝ) - 2 * γ)) *
        ((2 * π) ^ finrank ℝ V / ((volume (closure D)).toReal * volume.real (ball (0 : V) 1))) ^
          (1 - 2 * γ / finrank ℝ V) < K') :
    ∃ N : ℕ, ∀ {n : ℕ} (x : Fin n → V), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ K' * (n : ℝ) ^ (1 - 2 * γ / finrank ℝ V) := by
  set c₀ := (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V
  have hP : 0 < (2 * π) ^ finrank ℝ V := by positivity
  have hB := ball_real_pos (V := V)
  have hK2 : c₀ * A * (finrank ℝ V * volume.real (ball (0 : V) 1) / ((finrank ℝ V : ℝ) - 2 * γ)) *
      (1 / (c₀ * volume.real (ball (0 : V) 1))) ^ (1 - 2 * γ / finrank ℝ V) < 2 * K' := by
    have e1 : 1 / (c₀ * volume.real (ball (0 : V) 1)) =
        (2 * π) ^ finrank ℝ V / ((volume (closure D)).toReal * volume.real (ball (0 : V) 1)) := by
      simp only [c₀]; field_simp
    rw [e1]
    have e2 : c₀ * A * (finrank ℝ V * volume.real (ball (0 : V) 1) / ((finrank ℝ V : ℝ) - 2 * γ)) =
        2 * ((volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
          (2 * (2 * π) ^ finrank ℝ V * ((finrank ℝ V : ℝ) - 2 * γ))) := by
      simp only [c₀]; field_simp
    rw [e2, mul_assoc]; linarith
  obtain ⟨N, hN⟩ := design_rate_lt_sharp H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA hγ0 hγ
    (ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)) (sq_le_of hs)
    (fun η hη => let ⟨ρ₁, h⟩ := hsη η hη; ⟨ρ₁, sq_le_of h⟩) H.low (2 * K') hK2
  have hK'0 : 0 ≤ K' := by
    have : 0 ≤ (volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
        (2 * (2 * π) ^ finrank ℝ V * ((finrank ℝ V : ℝ) - 2 * γ)) *
        ((2 * π) ^ finrank ℝ V / ((volume (closure D)).toReal * volume.real (ball (0 : V) 1))) ^
          (1 - 2 * γ / finrank ℝ V) := by
      have : 0 < (finrank ℝ V : ℝ) - 2 * γ := by linarith
      have := H.vol
      positivity
    linarith
  refine ⟨⌈N⌉₊, fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, hI⟩ := H.design x hx hxD
  have hNn : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast hn)
  have hp : 0 ≤ (n : ℝ) ^ (1 - 2 * γ / finrank ℝ V) := by positivity
  have := le_half_of_ofReal (mul_nonneg (by linarith) hp) hI
    (hN n hNn _ hT _ hkm (H.christ x hx hxD) hmass)
  linarith

/-- **`gd-cor:rates`(c)**: for `s_v² ≤ A|ω|^{-d}` (`|ω| ≥ 1`), `limsup_n sup_T vᵀI_Tv/log n ≤ |D|A|S^{d-1}|/{2d(2π)^d}`
(with `|S^{d-1}| = d|B₁|`, `|D̄|` for `|D|`): every `K'` above the constant bounds `vᵀI_Tv/log n` for all large `n`. -/
theorem gd_cor_rates_c {D : Set V} {f s : V → ℝ} {CF M : ℝ} (H : RatesHyp D f s CF M) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ ω : V, 1 ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-(finrank ℝ V : ℝ))) (K' : ℝ)
    (hK' : (volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
        (2 * finrank ℝ V * (2 * π) ^ finrank ℝ V) < K') :
    ∃ N : ℕ, ∀ {n : ℕ} (x : Fin n → V), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x f s ≤ K' * Real.log n := by
  have hP : 0 < (2 * π) ^ finrank ℝ V := by positivity
  have hd : 0 < (finrank ℝ V : ℝ) := Nat.cast_pos.2 finrank_pos
  have hK2 : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * A * volume.real (ball (0 : V) 1) < 2 * K' := by
    have e : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * A * volume.real (ball (0 : V) 1) =
        2 * ((volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
          (2 * finrank ℝ V * (2 * π) ^ finrank ℝ V)) := by field_simp
    rw [e]; linarith
  obtain ⟨N, hN⟩ := design_rate_eq H.bdd H.vol CF M H.hCF f H.pos H.fm H.ratio H.slow hA
    (ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)) (fun ω hω => ENNReal.ofReal_le_ofReal (hs ω hω)) H.low
    (2 * K') hK2
  have hK'0 : 0 ≤ K' := by
    have : 0 ≤ (volume (closure D)).toReal * A * (finrank ℝ V * volume.real (ball (0 : V) 1)) /
        (2 * finrank ℝ V * (2 * π) ^ finrank ℝ V) := by
      have := H.vol; have := ball_real_pos (V := V); positivity
    linarith
  refine ⟨max ⌈N⌉₊ 1, fun {n} x hn hx hxD => ?_⟩
  obtain ⟨hT, hkm, hmass, hI⟩ := H.design x hx hxD
  have hNn : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have := le_half_of_ofReal (mul_nonneg (by linarith) hl) hI (hN n hNn _ hT _ hkm (H.christ x hx hxD) hmass)
  linarith

end Design

section SecondLimit

open GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Inputs of `prop:secondlimit` after Steps 0, 2 (consequence) and 3**: Step 0 inputs as in `P2SecondLimitInputs`
(symmetric kernel `k = |Π_h|²` with marginal `Π_h(ω,ω)`, integrability, `lem:trace`, `2J = c_D∫s²`); Step 1 pointwise
limits `s_h → s`, `Π_h(ω,ω) → Π_D(ω,ω)`; Step 2 two-sided bound `|Π_h(ω,ω) - c_D| ≤ C|ω|^{-1/4}` (`|ω| ≥ ρ₀`, `h`
small) and its consequence with `lem:fold`(3), `|s_h²(Π_h - c_D)| ≤ C(1+|ω|)^{-d-1/4}`; Steps 1, 2 (`eq:sl-loc`), 4:
`B_h → B_D`. -/
structure P2SecondLimitSteps {ι : Type*} (I J : ι → ℝ) (c : ℝ) (s pd : ι → E → ℝ) (k : ι → E × E → ℝ)
    (l : Filter ι) (sD pdD : E → ℝ) (BD C ρ₀ Cdom : ℝ) : Prop where
  sym : ∀ h ω η, k h (ω, η) = k h (η, ω)
  marg : ∀ h ω, ∫ η, k h (ω, η) = pd h ω
  int1 : ∀ h, Integrable (fun z : E × E => s h z.1 ^ 2 * k h z) (volume.prod volume)
  int2 : ∀ h, Integrable (fun z : E × E => s h z.1 * s h z.2 * k h z) (volume.prod volume)
  ints : ∀ h, Integrable (fun ω => s h ω ^ 2)
  intpd : ∀ h, Integrable (fun ω => s h ω ^ 2 * pd h ω)
  trace : ∀ h, 2 * I h = ∫ z, s h z.1 * s h z.2 * k h z ∂(volume.prod volume)
  whittle : ∀ h, 2 * J h = c * ∫ ω, s h ω ^ 2
  s_meas : ∀ h, Measurable (s h)
  pd_meas : ∀ h, Measurable (pd h)
  /-- Step 1: `s_h → s` pointwise. -/
  lim_s : ∀ ω, Tendsto (fun h => s h ω) l (nhds (sD ω))
  /-- Step 1: `Π_h(ω,ω) → Π_D(ω,ω)` pointwise. -/
  lim_pd : ∀ ω, Tendsto (fun h => pd h ω) l (nhds (pdD ω))
  /-- Step 2: `|Π_h(ω,ω) - c_D| ≤ C|ω|^{-1/4}` for `|ω| ≥ ρ₀`, uniformly in small `h`. -/
  two_sided : ∀ᶠ h in l, ∀ ω : E, ρ₀ ≤ ‖ω‖ → |pd h ω - c| ≤ C * ‖ω‖ ^ (-(1 / 4 : ℝ))
  /-- Step 2 with `lem:fold`(3): `|s_h²(Π_h - c_D)| ≤ C(1+|ω|)^{-d-1/4}`. -/
  dom : ∀ᶠ h in l, ∀ ω : E, |s h ω ^ 2 * (pd h ω - c)| ≤ Cdom * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4))
  /-- Steps 1, 2 (`eq:sl-loc`) and 4: `B_h → B_D`. -/
  limB : Tendsto (fun h => P2slB (s h) (k h)) l (nhds BD)

/-- **First claim of `prop:secondlimit`**: `|Π_D(ω,ω) - c_D| ≤ C|ω|^{-1/4}` for `|ω| ≥ ρ₀` ("letting `h → 0` for fixed
`ω` and using Step 1"). -/
theorem P2_secondlimit_piD {ι : Type*} {I J : ι → ℝ} {c : ℝ} {s pd : ι → E → ℝ} {k : ι → E × E → ℝ}
    {l : Filter ι} [l.NeBot] {sD pdD : E → ℝ} {BD C ρ₀ Cdom : ℝ}
    (H : P2SecondLimitSteps I J c s pd k l sD pdD BD C ρ₀ Cdom) (ω : E) (hω : ρ₀ ≤ ‖ω‖) :
    |pdD ω - c| ≤ C * ‖ω‖ ^ (-(1 / 4 : ℝ)) :=
  le_of_tendsto (((H.lim_pd ω).sub_const c).abs) (H.two_sided.mono fun h hh => hh ω hω)

/-- **Step 3 of `prop:secondlimit`**: `A_h → A_D`, and `A_D` is finite (`s²(Π_D - c_D)` integrable), by dominated
convergence with the bound `C(1+|ω|)^{-d-1/4}`. -/
theorem P2_secondlimit_A {ι : Type*} {I J : ι → ℝ} {c : ℝ} {s pd : ι → E → ℝ} {k : ι → E × E → ℝ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {sD pdD : E → ℝ} {BD C ρ₀ Cdom : ℝ}
    (H : P2SecondLimitSteps I J c s pd k l sD pdD BD C ρ₀ Cdom) :
    Tendsto (fun h => P2slA c (s h) (pd h)) l (nhds (P2slA c sD pdD)) ∧
      Integrable (fun ω => sD ω ^ 2 * (pdD ω - c)) := by
  have hbd : Integrable (fun ω : E => Cdom * (1 + ‖ω‖) ^ (-((d : ℝ) + 1 / 4))) :=
    (integrable_one_add_norm (by simp)).const_mul Cdom
  have hlim : ∀ ω, Tendsto (fun h => s h ω ^ 2 * (pd h ω - c)) l (nhds (sD ω ^ 2 * (pdD ω - c))) :=
    fun ω => ((H.lim_s ω).pow 2).mul ((H.lim_pd ω).sub_const c)
  have hmeas : ∀ h, AEStronglyMeasurable (fun ω => s h ω ^ 2 * (pd h ω - c)) :=
    fun h => (((H.s_meas h).pow_const 2).mul ((H.pd_meas h).sub_const c)).aestronglyMeasurable
  refine ⟨tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
    (H.dom.mono fun h hh => Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hh ω) hbd
    (Eventually.of_forall hlim), ?_⟩
  refine hbd.mono' (aestronglyMeasurable_of_tendsto_ae l hmeas
    (Eventually.of_forall hlim)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (hlim ω).abs (H.dom.mono fun h hh => hh ω)

/-- **`prop:secondlimit`** from Steps 0–3 (Step 0 and the assembly from `MLEJets/SecondOrder.lean`, Step 3 proved
here): `I_{h,JJ} - J_{h,JJ} → L_D = ½(A_D - B_D)`, `A_D = ∫s²(Π_D - c_D)` finite; and `|Π_D - c_D| ≤ C|ω|^{-1/4}`. -/
theorem P2_prop_secondlimit_steps {ι : Type*} {I J : ι → ℝ} {c : ℝ} {s pd : ι → E → ℝ} {k : ι → E × E → ℝ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {sD pdD : E → ℝ} {BD C ρ₀ Cdom : ℝ}
    (H : P2SecondLimitSteps I J c s pd k l sD pdD BD C ρ₀ Cdom) :
    Tendsto (fun h => I h - J h) l (nhds ((1 / 2) * (P2slA c sD pdD - BD))) ∧
      Integrable (fun ω => sD ω ^ 2 * (pdD ω - c)) ∧
      ∀ ω : E, ρ₀ ≤ ‖ω‖ → |pdD ω - c| ≤ C * ‖ω‖ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hA, hint⟩ := P2_secondlimit_A H
  exact ⟨P2_prop_secondlimit ⟨H.sym, H.marg, H.int1, H.int2, H.ints, H.intpd, H.trace, H.whittle, hA, H.limB⟩,
    hint, P2_secondlimit_piD H⟩

end SecondLimit

end MLEJets.Partials19c
