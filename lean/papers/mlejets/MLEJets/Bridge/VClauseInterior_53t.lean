import Mathlib
import MLEJets.Bridge.CorQuadPaper_53s
import GaussianLean.Tapers.SlowLogGrad

/-!
# `cor:quad`, preamble clause `V_j ≍ N^{-(d-2γ_j)}` for `γ_j < d/2` in paper form; helpers for D7

Paper: `supp/part1.tex` l.867ff., preamble of Corollary `cor:quad`: "`V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` with
`κ_χ = L^d/(|D|eff(χ))`; `V_j ≍ N^{-(d-2γ_j)}` for `γ_j < d/2` with an explicit constant".

* **`V_clause_interior_paper_53t`** (review 53s, D6): under the Theorem-3 hypotheses on the field (`AssC`, known
  smoothness), a taper `χ ≢ 0`, a domain with `|∂D| = 0`, `|D̄| > 0`, and the paper's
  `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` (`kappaChi_53b`, `GcContBd_52y`, `contD_53b`):
  `V_j ∼ 2(d-2γ_j)(2π)^d(G⁻¹)_{jj}/(|D̄| eff(χ) ‖ẽ_j‖²) · N^{-(d-2γ_j)}`, `N = h^{-a}`, along any filter with
  `h → 0⁺`. `eff(χ) = effTap` and `‖ẽ_j‖² = sphNormSq_53e` are the paper's constants; nothing is free.
  
* `slowVar_of_logGrad_53t`: `ass:tr-density`(ii) (`SlowVar f`) from `f = e^ℓ` differentiable and
  `|∂_{ω_k} log f| ≤ C/(1+|ω|)` (the hypothesis `hlog` of `cor:quad`(b)); no `ass:nlglobal` needed.
* `stratM0_53t`, `stratM0_spec_53t`: a canonical index shift `m₀` (the least one) after which every stratified
  design has at least one cell, so that the preamble part and the `ass:nlglobal` part of `cor:quad`(b), design
  (II), speak about the same model.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Asymptotics Set
open scoped Topology

namespace MLEJets.CorQuadR53t

open GaussianLean GaussianLean.ContPathR52s MLEJets.Bridge MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52y
  MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.CorQuadR53q MLEJets.StratInfoR53i

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Preamble clause of `cor:quad`, `γ_j < d/2`, paper form** (review 53s, D6): the paper's
`V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` satisfies `V_j ∼ 2(d-2γ_j)(2π)^d(G⁻¹)_{jj}/(|D̄| eff(χ)‖ẽ_j‖²) N^{-(d-2γ_j)}`,
`N = h^{-a}`, under the Theorem-3 hypotheses on the field (`AssC`, `d < 2β`, `γ₀ = 0`, `γ` increasing,
`γ ≤ d/2 < γ_R`), a taper `χ ≢ 0`, and a domain with `|∂D| = 0`, `|D̄| > 0`.

Remark (band rounding): `contD_53b` sums over the frequencies `K₀ ≤ ‖2πm/L‖ ≤ ⌊h^{-a}⌋ - 1`
(`cutoff_53b a h = ⌊h^{-a}⌋ - 1`), i.e. the paper's band `K₀ ≤ |k| ≤ N` with `N` rounded down to an integer;
since `(⌊N⌋-1)/N → 1`, the rounding does not change the asymptotics, and the constant is stated against the
unrounded `N = h^{-a}`. -/
theorem V_clause_interior_paper_53t {J : ℕ} {χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (j : Fin (J + 1)) (hj : γ j < d / 2) {V : ι → ℝ}
    (hV : ∀ i, V i = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j / contD_53b b χ L K₀ (cutoff_53b a (h i)) j) :
    V ~[l] fun i => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D * sphNormSq_53e e j) *
        (h i ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
  have := nontrivial_freq_53e hd
  have hβ : 0 ≤ β := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR' : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR'
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := MLEJets.ContPathBridgeR52x.paperFT_ne_zero_52x hχ hχ0
  have heff := effTap_pos_53q hχ hχ0 hfr hvol
  have hV' : ∀ i, V i = L ^ (d : ℝ) / ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D) *
      ((GcContBd_52y e γ)⁻¹) j j / contD_53b b χ L K₀ (cutoff_53b a (h i)) j := fun i => by
    rw [hV, V_paper_eq_53q hχ hχ0 L hfr hvol]
  have h1 := contV_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK ha hh j hj hvol heff hV'
  rwa [ejConst_eq_53e hd j hj] at h1

/-- The explicit constant of `V_clause_interior_paper_53t` is positive. -/
theorem V_const_pos_53t {J : ℕ} {χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0)
    {D : Set E} (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    (j : Fin (J + 1)) (hj : γ j < d / 2) :
    0 < 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D * sphNormSq_53e e j) := by
  have := nontrivial_freq_53e hd
  have hβ : 0 ≤ β := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR' : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR'
  have heff := effTap_pos_53q hχ hχ0 hfr hvol
  have hGj := ginv_diag_pos_53q HC hd hβd hγ0 hmono hγle hγR j
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV HC.e_even hd j (by linarith) (HC.e_ne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  rw [← ejConst_eq_53e hd j hj]
  positivity

/-- `ass:tr-density`(ii) from `|∂_{ω_k} log f| ≤ C/(1+|ω|)`, `f = e^ℓ` differentiable. -/
theorem slowVar_of_logGrad_53t {ℓ0 : E → ℝ} (hfd : Differentiable ℝ fun ω => Real.exp (ℓ0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (ℓ0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖)) :
    Taper.SlowVar fun ω : E => Real.exp (ℓ0 ω) := by
  intro R η hη
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun ω ζ _ hζ => ?_⟩
    have : ζ = 0 := norm_le_zero_iff.1 (hζ.trans hR)
    rw [this, add_zero]
    nlinarith [Real.exp_pos (ℓ0 ω)]
  obtain ⟨ρ₀, H⟩ := slow_of_logGrad_unif (d := d) Cl hR hη
  exact ⟨ρ₀, fun ω ζ hω hζ => H _ (fun _ => Real.exp_pos _) hfd hlog ω ζ hω hζ⟩

open Classical in
/-- The canonical index shift for design (II): the least `m₀` with `#cells(h_{m+m₀}) ≥ 1` for every `m`
(`0` if there is none, which does not happen under `stratM0_spec_53t`). -/
noncomputable def stratM0_53t (D : Set E) (h : ℕ → ℝ) : ℕ :=
  if hex : ∃ m₀ : ℕ, ∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard then Nat.find hex else 0

/-- From `stratM0_53t` on, every stratified design has at least one cell. -/
theorem stratM0_spec_53t (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) :
    ∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard := by
  classical
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hn.eventually_ge_atTop 1)
  have hex : ∃ m₀ : ℕ, ∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard :=
    ⟨m₀, fun m => hm₀ _ (Nat.le_add_left _ _)⟩
  have e : stratM0_53t D h = Nat.find hex := by
    unfold stratM0_53t; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [e]
  exact Nat.find_spec hex

end MLEJets.CorQuadR53t
