import MLEJets.Bridge.LemTrSigmaPaper_55e
import MLEJets.Bridge.LkMainHyps_56e

/-!
# `thm:lk-verify` (supp/tool_lik.tex): setting, hypotheses (V1)-(V3), conclusions

**Setting** (`VerData_57c`, `Std_57c`). At stage `n` there are `sz n` observations at `t n k ∈ ℝ^d` (on grids `n ↦ h_n → 0`,
`sz n = #G_{h_n}`; `sz n → ∞`). Frequencies range over `Ω n` (`ℝ^d`, or the cell `C_h`). `F n` is the density of the base point on
`Ω n`, `0` off `Ω n` (`f₀`; on grids the folded density `f_{0,h}`), `s = σ_{ε,0} ≥ 0` the noise standard deviation (`0`: no
noise). `V = {w_c = (∑_k c_k e^{i⟨t_k,·⟩}, s c)} ⊂ L²(F) ⊕ ℓ²(T_n)`; `vNormSq_55e`, `sigmaG_55e` (`σ(g ⊕ c₀)`), `christK_55e`,
`varkappa_55e` (`ϰ`), `muT_55e` (the spectral measure) are the paper's objects for `(F n, s, t n)`.
`noise = some ε`: `σ_ε²` is the coordinate `ε` of `ϑ` (then `s > 0`); every other coordinate is a jet coordinate.
`r n (ϑ,η) ω = f_{ϑ,η}(ω)/F n ω - 1`, with first and second derivatives `D1`, `D2` in `(ϑ,η)`.
Local coordinates `ϑ = ϑ₀ + Δu`; the symbols are `R_{u,η} = r ⊕ r_n`, `r_n = Δ_{εε}u_ε/σ_{ε,0}²`.

`C²` in `(ϑ,η)` on a convex set `S`, possibly without interior (`H` may be a point), is `C2Jet_57c f D1 D2 S`: `D1`, `D2` are
derivatives within `S`, `D2` is continuous on `S` and symmetric.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open GaussianLean.Skeleton.LK (EigBdd)
open scoped ENNReal ComplexConjugate

/-- `D1`, `D2` are the first and second derivatives of `f` within `S`; `D2` is continuous on `S` and symmetric. -/
structure C2Jet_57c {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (f : P → ℝ) (D1 : P → P →L[ℝ] ℝ)
    (D2 : P → P →L[ℝ] P →L[ℝ] ℝ) (S : Set P) : Prop where
  d1 : ∀ p ∈ S, HasFDerivWithinAt f (D1 p) S p
  d2 : ∀ p ∈ S, HasFDerivWithinAt D1 (D2 p) S p
  cont : ContinuousOn D2 S
  symm : ∀ p ∈ S, ∀ x y, D2 p x y = D2 p y x

/-- The data at one base point; see the module docstring. -/
structure VerData_57c (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] (d : ℕ) where
  sz : ℕ → ℕ
  t : ∀ n, Fin (sz n) → EuclideanSpace ℝ (Fin d)
  Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))
  F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  s : ℝ
  noise : Option (Fin q)
  ϑ0 : ℕ → Fin q → ℝ
  Δ : ℕ → Fin q → ℝ
  r : ℕ → (Fin q → ℝ) × N → EuclideanSpace ℝ (Fin d) → ℝ
  D1 : ℕ → (Fin q → ℝ) × N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) × N →L[ℝ] ℝ)
  D2 : ℕ → (Fin q → ℝ) × N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) × N →L[ℝ] (Fin q → ℝ) × N →L[ℝ] ℝ)

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace VerData_57c

variable (𝒟 : VerData_57c q N d)

/-- `(u,η) ↦ (ϑ₀ + Δu, η)`. -/
def pt (n : ℕ) (p : (Fin q → ℝ) × N) : (Fin q → ℝ) × N := (fun a => 𝒟.ϑ0 n a + 𝒟.Δ n a * p.1 a, p.2)

/-- The linear part `(u,η) ↦ (Δu, η)` of `pt`. -/
def sc (n : ℕ) : (Fin q → ℝ) × N →L[ℝ] (Fin q → ℝ) × N :=
  (ContinuousLinearMap.pi fun a => 𝒟.Δ n a • (ContinuousLinearMap.proj a : (Fin q → ℝ) →L[ℝ] ℝ)).prodMap
    (ContinuousLinearMap.id ℝ N)

/-- `r_{u,η}(ω)`. -/
def ru (n : ℕ) (p : (Fin q → ℝ) × N) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := 𝒟.r n (𝒟.pt n p) ω

/-- The derivative of `r_{u,η}(ω)` in `(u,η)`. -/
def r1 (n : ℕ) (p : (Fin q → ℝ) × N) (ω : EuclideanSpace ℝ (Fin d)) : (Fin q → ℝ) × N →L[ℝ] ℝ :=
  (𝒟.D1 n (𝒟.pt n p) ω).comp (𝒟.sc n)

/-- The second derivative of `r_{u,η}(ω)` in `(u,η)`. -/
def r2 (n : ℕ) (p : (Fin q → ℝ) × N) (ω : EuclideanSpace ℝ (Fin d)) :
    (Fin q → ℝ) × N →L[ℝ] (Fin q → ℝ) × N →L[ℝ] ℝ :=
  (𝒟.D2 n (𝒟.pt n p) ω).bilinearComp (𝒟.sc n) (𝒟.sc n)

/-- The noise part `r_n = Δ_{εε}u_ε/σ_{ε,0}²`. -/
def rn (n : ℕ) (u : Fin q → ℝ) : ℝ := 𝒟.noise.elim 0 fun e => 𝒟.Δ n e * u e / 𝒟.s ^ 2

/-- The noise part of `∂_{u_a}R`: `Δ_{εε}/σ_{ε,0}²` for `a = ε`, `0` for a jet coordinate. -/
def rnd (n : ℕ) (a : Fin q) : ℝ := if 𝒟.noise = some a then 𝒟.Δ n a / 𝒟.s ^ 2 else 0

/-- The direction `∂_a`. -/
def ea (a : Fin q) : (Fin q → ℝ) × N := (Pi.single a 1, 0)

/-- `Σ₀ = Σ[F] + σ_{ε,0}²I`. -/
def Sig0 (n : ℕ) : Matrix (Fin (𝒟.sz n)) (Fin (𝒟.sz n)) ℝ := specCov volume (𝒟.t n) (𝒟.F n) + 𝒟.s ^ 2 • 1

/-- `∂_{u_a}Σ_{u,η}` at `(0,η)`. -/
def dSig (n : ℕ) (η : N) (a : Fin q) : Matrix (Fin (𝒟.sz n)) (Fin (𝒟.sz n)) ℝ :=
  specCov volume (𝒟.t n) (fun ω => 𝒟.r1 n (0, η) ω (ea a) * 𝒟.F n ω) + (𝒟.rnd n a * 𝒟.s ^ 2) • 1

/-- `Γ_n = ΔI_nΔ` at the base point `(ϑ₀,η)`: `½tr(Σ₀⁻¹∂_{u_a}Σ Σ₀⁻¹∂_{u_b}Σ)`. -/
def Gam (n : ℕ) (η : N) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => (1 / 2 : ℝ) * ((𝒟.Sig0 n)⁻¹ * 𝒟.dSig n η a * ((𝒟.Sig0 n)⁻¹ * 𝒟.dSig n η b)).trace

end VerData_57c

/-- **Standing setting at stage `n`**: `F n ≥ 0` measurable, integrable, `0` off the measurable set `Ω n`; the observation
vectors are linearly independent (`Σ₀` nonsingular). -/
structure StdAt_57c (𝒟 : VerData_57c q N d) (n : ℕ) : Prop where
  Ω_meas : MeasurableSet (𝒟.Ω n)
  F_meas : Measurable (𝒟.F n)
  F_nonneg : ∀ ω, 0 ≤ 𝒟.F n ω
  F_int : Integrable (𝒟.F n)
  F_off : ∀ ω ∉ 𝒟.Ω n, 𝒟.F n ω = 0
  indep : ∀ c : Fin (𝒟.sz n) → ℂ, vNormSq_55e (𝒟.F n) 𝒟.s (𝒟.t n) c = 0 → c = 0

/-- **Standing setting** on `𝒰ₙ × H`, for all large `n`; `Δ` has positive entries; `s > 0` if `σ_ε²` is a coordinate;
`r = f_p/F - 1` with `f_p ≥ 0`, measurable in `ω`. -/
structure Std_57c (𝒟 : VerData_57c q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop where
  sz_top : Tendsto 𝒟.sz atTop atTop
  good : ∀ᶠ n in atTop, StdAt_57c 𝒟 n
  s_nonneg : 0 ≤ 𝒟.s
  s_pos : ∀ e, 𝒟.noise = some e → 0 < 𝒟.s
  Δ_pos : ∀ᶠ n in atTop, ∀ a, 0 < 𝒟.Δ n a
  r_meas : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, Measurable (𝒟.ru n (u, η))
  r_pos : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω ∈ 𝒟.Ω n, 0 ≤ 1 + 𝒟.ru n (u, η) ω

/-! ### The conclusions -/

/-- `⟨(I+R)w,w⟩ = ∫(1+r)|w₁|²F + (1+ρ)‖w₂‖²`, `R = r ⊕ ρ`. -/
def quadF_57c (F : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) (c : Fin n → ℂ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal ((1 + r ω) * ‖trig t c ω‖ ^ 2 * F ω)) + ENNReal.ofReal ((1 + ρ) * (s ^ 2 * ∑ k, ‖c k‖ ^ 2))

/-- The spectrum of `I + ΠRΠ` on `V` lies in `[c,C]`: `c‖w‖² ≤ ⟨(I+R)w,w⟩ ≤ C‖w‖²`, `w ∈ V`. -/
def SpecIn_57c (F : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d) → ℝ) (ρ c C : ℝ) : Prop :=
  ∀ a : Fin n → ℂ, ENNReal.ofReal c * vNormSq_55e F s t a ≤ quadF_57c F s t r ρ a ∧
    quadF_57c F s t r ρ a ≤ ENNReal.ofReal C * vNormSq_55e F s t a

variable (𝒟 : VerData_57c q N d)

/-- **(F1)**: the spectrum of `I + E_{u,η}` on `V` lies in `[c₁,C₁]`, `c₁ > 0`, and `σ(R_{u,η}) ≤ C₁`, on `𝒰ₙ × H`. -/
def F1_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
    SpecIn_57c (𝒟.F n) 𝒟.s (𝒟.t n) (𝒟.ru n (u, η)) (𝒟.rn n u) c₁ C₁ ∧
    sigmaG_55e (𝒟.F n) 𝒟.s (𝒟.t n) (𝒟.ru n (u, η)) (𝒟.rn n u) ≤ ENNReal.ofReal C₁

/-- **(F2)**: `sup{σ(∂_{u_a}R_{u,η}) : u ∈ 𝒰ₙ, |u| ≤ T, η ∈ H} → 0` for every `T` and every coordinate `a`, the noise coordinate
included (under (P), `𝒰ₙ ⊇ {|u| ≤ T}` for large `n`). -/
def F2_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ‖u‖ ≤ T → ∀ η ∈ H, ∀ a,
    sigmaG_55e (𝒟.F n) 𝒟.s (𝒟.t n) (fun ω => 𝒟.r1 n (u, η) ω (VerData_57c.ea a)) (𝒟.rnd n a) ≤ ENNReal.ofReal ε

/-- `⟨w_c, w_{c'}⟩` in `L²(F) ⊕ ℓ²(T_n)`. -/
def vInner_57c (F : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (c c' : Fin n → ℂ) : ℂ :=
  (∫ ω, conj (trig t c ω) * trig t c' ω * (F ω : ℂ)) + (s : ℂ) ^ 2 * ∑ k, conj (c k) * c' k

/-- **(F3)** for one stage: `‖GΠ‖²_HS ≤ ∫g²dμ + c²n` and `tr(Π|G|Π) ≤ ∫|g|dμ + |c|n` for every symbol `G = g ⊕ c`, the left sides
computed in any orthonormal basis `w_{A_1},…,w_{A_n}` of `V`. -/
def F3at_57c (F : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ A : Fin n → Fin n → ℂ, (∀ i k, vInner_57c F s t (A i) (A k) = if i = k then 1 else 0) →
    ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → ∀ c : ℝ,
      ∑ i, gNormSq_55e F s t g c (A i) ≤ (∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ) + ENNReal.ofReal (c ^ 2 * n) ∧
      ∑ i, ((∫⁻ ω, ENNReal.ofReal (|g ω| * ‖trig t (A i) ω‖ ^ 2 * F ω)) +
          ENNReal.ofReal (|c| * (s ^ 2 * ∑ k, ‖A i k‖ ^ 2))) ≤
        (∫⁻ ω, ENNReal.ofReal |g ω| ∂μ) + ENNReal.ofReal (|c| * n)

/-- **(F3)** with the measures `μ n`. -/
def F3_57c (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ᶠ n in atTop, F3at_57c (𝒟.F n) 𝒟.s (𝒟.t n) (μ n)

/-- **(F4)** without the eigenvalue condition: `M_a ≥ 0`, `∫M_a²dμ ≤ C`, `∫M_a⁴dμ → 0`, `sup_{|ω|≤A}M_a → 0` for every `A`, for the
jet coordinates; with noise, `Δ_{εε}²n ≤ C` and `Δ_{εε} → 0`. -/
def F4_57c (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) (M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ a, 𝒟.noise ≠ some a → (∀ᶠ n in atTop, ∀ ω, 0 ≤ M n a ω) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (M n a ω ^ 2) ∂(μ n) ≤ ENNReal.ofReal C) ∧
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (M n a ω ^ 4) ∂(μ n)) atTop (𝓝 0) ∧
    ∀ A ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ A → M n a ω ≤ ε) ∧
  ∀ e, 𝒟.noise = some e → (∃ C : ℝ, ∀ᶠ n in atTop, 𝒟.Δ n e ^ 2 * 𝒟.sz n ≤ C) ∧ Tendsto (fun n => 𝒟.Δ n e) atTop (𝓝 0)

/-- **(F5)**: `∫_{|ω|≤A}|g|dμ ≤ CA^d sup_{|ω|≤A}|g|`, `∫_{|ω|>A}g²dμ ≤ C∫_{|ω|>A}g²dω`, `A ≥ 1`, the integral over `Ω n`. -/
def F5_57c (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
    (∀ B : ℝ, (∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ A → |g ω| ≤ B) →
      ∫⁻ ω in closedBall 0 A, ENNReal.ofReal |g ω| ∂(μ n) ≤ ENNReal.ofReal (C * A ^ d * B)) ∧
    ∫⁻ ω in (closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) ∂(μ n) ≤
      ENNReal.ofReal C * ∫⁻ ω in (closedBall 0 A)ᶜ ∩ 𝒟.Ω n, ENNReal.ofReal (g ω ^ 2)

/-- **(E)** on `𝒰ₙ × H`: `r_{u,η}(ω)` is `C²` in `(u,η)`, `|∂_{u_a}r| ≤ M_a`, `|∂_{u_a}∂_{u_b}r| ≤ M_aM_b` for jet coordinates
(the noise part is `rn`, by definition `Δ_{εε}u_ε/σ_{ε,0}²`; `r` does not depend on `u_ε`). -/
def E_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n,
    C2Jet_57c (fun p => 𝒟.ru n p ω) (fun p => 𝒟.r1 n p ω) (fun p => 𝒟.r2 n p ω) (𝒰 n ×ˢ H) ∧
    ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      (∀ a, 𝒟.noise ≠ some a → |𝒟.r1 n (u, η) ω (VerData_57c.ea a)| ≤ M n a ω) ∧
      (∀ a b, 𝒟.noise ≠ some a → 𝒟.noise ≠ some b →
        |𝒟.r2 n (u, η) ω (VerData_57c.ea a) (VerData_57c.ea b)| ≤ M n a ω * M n b ω) ∧
      ∀ e, 𝒟.noise = some e → 𝒟.r1 n (u, η) ω (VerData_57c.ea e) = 0

/-- **(N)** on `𝒰ₙ × H` with the weight `W n` for `w'`: `|∂_ηr| ≤ CW`, `|∂_{u_a}∂_ηr| ≤ M_aW`, `|∂_η²r| ≤ CW`. -/
def N_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
    (∀ x : N, |𝒟.r1 n (u, η) ω (0, x)| ≤ C * W n ω * ‖x‖) ∧
    (∀ a, 𝒟.noise ≠ some a → ∀ x : N, |𝒟.r2 n (u, η) ω (VerData_57c.ea a) (0, x)| ≤ M n a ω * W n ω * ‖x‖) ∧
    ∀ x y : N, |𝒟.r2 n (u, η) ω (0, x) (0, y)| ≤ C * W n ω * ‖x‖ * ‖y‖

/-! ### The hypotheses -/

/-- The weight `e_n = (1+|ω|)^{κ_n}`; `κ_n = 0` in the bounded case. -/
def eW_57c (κ : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ω‖) ^ κ n

/-- `w_γ = (1+|ω|)^{-γ}` (on `C_h`, `|ω|` is the distance to the dual lattice, so this is also `m_γ`). -/
def wW_57c (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ω‖) ^ (-γ)

/-- **(V1)**: `μ` satisfies (F3) and `dμ/dω ≤ C₀` on `Ω n` (`0` off `Ω n`). -/
def V1_57c (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  F3_57c 𝒟 μ ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal C₀ • (volume.restrict (𝒟.Ω n))

/-- **(V2), bounds**, with the constant `Cb`, in `(ϑ,η)`-coordinates at the points `(ϑ₀+Δu,η)`, `(u,η) ∈ 𝒰ₙ × H`. -/
def V2_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : ℝ) (κ : ℕ → ℝ)
    (Cb : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n,
    C2Jet_57c (fun p => 𝒟.r n p ω) (fun p => 𝒟.D1 n p ω) (fun p => 𝒟.D2 n p ω) (𝒟.pt n '' (𝒰 n ×ˢ H)) ∧
    ∀ u ∈ 𝒰 n, ∀ η ∈ H, let p := 𝒟.pt n (u, η)
      (∀ e, 𝒟.noise = some e → 𝒟.D1 n p ω (VerData_57c.ea e) = 0) ∧
      (∀ a, 𝒟.noise ≠ some a → |𝒟.D1 n p ω (VerData_57c.ea a)| ≤ Cb * m n a ω * eW_57c κ n ω) ∧
      (∀ a b, 𝒟.noise ≠ some a → 𝒟.noise ≠ some b →
        |𝒟.D2 n p ω (VerData_57c.ea a) (VerData_57c.ea b)| ≤ Cb * m n a ω * m n b ω * eW_57c κ n ω) ∧
      (∀ x : N, |𝒟.D1 n p ω (0, x)| ≤ Cb * wW_57c γ' ω * eW_57c κ n ω * ‖x‖) ∧
      (∀ x y : N, |𝒟.D2 n p ω (0, x) (0, y)| ≤ Cb * wW_57c γ' ω * eW_57c κ n ω * ‖x‖ * ‖y‖) ∧
      ∀ a, 𝒟.noise ≠ some a → ∀ x : N,
        |𝒟.D2 n p ω (VerData_57c.ea a) (0, x)| ≤ Cb * m n a ω * wW_57c γ' ω * eW_57c κ n ω * ‖x‖

/-- **(V2), bounded case**: `e_n = 1`, `1 + r ∈ [c,C]`. -/
def V2bdd_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (κ : ℕ → ℝ) : Prop :=
  (∀ n, κ n = 0) ∧ ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω ∈ 𝒟.Ω n,
    c ≤ 1 + 𝒟.ru n (u, η) ω ∧ 1 + 𝒟.ru n (u, η) ω ≤ C

/-- **(V2), truncated case**: `κ_n → 0`, `κ_n log n ≤ C`, `1 + r ≤ Ce_n`, `1 + r ∈ [c_A,C_A]` for `|ω| ≤ n^A` (every `A`),
`F ≤ C(1+|ω|)^{-2β₀}`, `2β₀ > d`, `ϰ ≤ n^C`, `m_a ≤ C log n + C log(1+|ω|)`; and `Δ_{aa} ≤ n^C` for the jet coordinates (the paper's
proof uses `Δ_{aa} ≤ C`). -/
def V2trunc_57c (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
  ∃ C β₀ : ℝ, (d : ℝ) < 2 * β₀ ∧ (∀ᶠ n in atTop, κ n * Real.log (𝒟.sz n) ≤ C) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω ∈ 𝒟.Ω n, 1 + 𝒟.ru n (u, η) ω ≤ C * eW_57c κ n ω) ∧
    (∀ A : ℝ, ∃ cA CA : ℝ, 0 < cA ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ A →
      cA ≤ 1 + 𝒟.ru n (u, η) ω ∧ 1 + 𝒟.ru n (u, η) ω ≤ CA) ∧
    (∀ᶠ n in atTop, ∀ ω, 𝒟.F n ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β₀))) ∧
    (∀ᶠ n in atTop, varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ C)) ∧
    (∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → ∀ ω ∈ 𝒟.Ω n,
      m n a ω ≤ C * Real.log (𝒟.sz n) + C * Real.log (1 + ‖ω‖)) ∧
    ∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → 𝒟.Δ n a ≤ (𝒟.sz n : ℝ) ^ C

/-- `Δ_{aa} sup m_a → 0`. -/
def V3sup_57c (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin q) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, 𝒟.Δ n a * m n a ω ≤ ε

/-- `Δ_{aa}⁴∫m_a⁴dμ → 0` and `Δ_{aa} sup_{|ω|≤n^A}m_a → 0` for every `A`. -/
def V3four_57c (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin q) : Prop :=
  Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 4) ∂(μ n)) atTop (𝓝 0) ∧
  ∀ A : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ A → 𝒟.Δ n a * m n a ω ≤ ε

/-- **(V3)** without the eigenvalue bound: envelopes measurable and `≥ 0`; `Δ_{aa}²∫m_a²dμ ≤ C`; `Δ_{aa} sup m_a → 0`, or in the
truncated case (`tr`) `V3four`; with noise `1 + r_n ∈ [c,C]` on `𝒰ₙ`, `Δ_{εε}²n ≤ C`, `Δ_{εε} → 0`. -/
def V3_57c (tr : Prop) (𝒰 : ℕ → Set (Fin q → ℝ)) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ a, 𝒟.noise ≠ some a → (∀ n, Measurable (m n a)) ∧ (∀ n ω, 0 ≤ m n a ω) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) ≤ ENNReal.ofReal C) ∧
    (V3sup_57c 𝒟 m a ∨ (tr ∧ V3four_57c 𝒟 μ m a))) ∧
  ∀ e, 𝒟.noise = some e → (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, c ≤ 1 + 𝒟.rn n u ∧ 1 + 𝒟.rn n u ≤ C) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, 𝒟.Δ n e ^ 2 * 𝒟.sz n ≤ C) ∧ Tendsto (fun n => 𝒟.Δ n e) atTop (𝓝 0)

end MLEJets.Verify57c
