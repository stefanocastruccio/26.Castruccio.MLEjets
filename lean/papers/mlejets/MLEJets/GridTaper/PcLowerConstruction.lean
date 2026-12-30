import MLEJets.GridTaper.PcLowerGrad
import MLEJets.GridTaper.TaperGrad
import GaussianLean.Tapers.GridCovariance

/-!
# `lem:pc-lower` with the grid realization of Construction 1

Construction 1 of the paper: on the design `J ⊂ ℤ^d` (grid points `t_j = hj` in `D`), `V = ℂ^J`, `Π = I`,
`Σ = Σ[F_h]`, `Σ'_v = Σ[s_vF_h]` (`gridCovC`: `Σ[w]_{jl} = ∫_{C_h}w e^{i⟨ω,t_j-t_l⟩}`), `S_v = Σ^{-1/2}Σ'_vΣ^{-1/2}`,
`u_k = Σ^{1/2}a^k/‖Σ^{1/2}a^k‖` with the tapered exponentials `a^k = gridVec h χ k` (supported in the design because
`χ` vanishes at the grid points outside `J`). Then `tr(ΠS_vΠS_v) = tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v)`,
`⟨S_vu_k,u_k⟩ = a^{k*}Σ'_va^k/a^{k*}Σa^k = sQ(F_h,s_v)(k)/N_k` and `⟨u_k,u_l⟩ = P_{kl}/√(N_kN_l)`.

* `traceLowerBound_construction1`: the trace lower-bound principle (`TraceLowerBound`) for
  `T = Re tr(Σ⁻¹Σ'Σ⁻¹Σ')`, `σ_k = sQ/N_k`, from the whitening step `traceLowerBound_whiten`, `gridCovC_posDef` and
  the quadratic-form identities `quad_gridCovC_gridVec(_self, _s)` (library `GaussianLean/Tapers/GridCovariance.lean`),
  given the Gram row sums `∑_l (|P_{kl}|/√(N_kN_l))² ≤ g₀ + η'` and `N_k > 0`;
* `pc_lower_construction1`: **`lem:pc-lower`** on the lattice cells `Λ = (2π/L)ℤ^d` with the gradient hypothesis
  (`pc_lower_cells_grad`) and the grid realization of Construction 1: `N_k > 0` from `taper_lower`, the Gram row
  sums from `lem:taper`(3) (`taper_three`, `g₀ = L^d∫χ⁴/(∫χ²)²`, any `η' > 0` once `ρ ≥ ρ₀(η')`); no hypothesis on
  `Π, S, u_k` is left.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace MLEJets.PcLower
open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Matrix
open GaussianLean.Poisson
open scoped Real ComplexConjugate ComplexOrder
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma star_smul_dot_mulVec_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (c c' : ℂ) (x y : ι → ℂ) :
    star (c • x) ⬝ᵥ M *ᵥ (c' • y) = (star c * c') * (star x ⬝ᵥ M *ᵥ y) := by
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **Construction 1 gives the trace lower-bound principle.** For `F` with the ratio bound, a design `J` outside which
`χ` vanishes on the grid, a measurable bounded `s`, points `k_κ` (`κ ∈ K`) with `N_k > 0` and Gram row sums
`∑_l (|P_{kl}|/√(N_kN_l))² ≤ g₀ + η'`:
`TraceLowerBound (ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹) ν η (Re tr(Σ⁻¹Σ'Σ⁻¹Σ')) (sQ/N_k)` with `Σ = Σ[F]`, `Σ' = Σ[sF]`. -/
theorem traceLowerBound_construction1 {F : E → ℝ} {Cf Mf : ℝ} (hF : DensityRatio F Cf Mf) {h : ℝ} (hh : 0 < h)
    {χ : E → ℝ} {J : Finset (Fin d → ℤ)} (hJ : ∀ m, m ∉ J → χ (h • zE m) = 0)
    {s : E → ℝ} {Sinf : ℝ} (hs : Measurable s) (hsinf : ∀ ω, |s ω| ≤ Sinf)
    {K : Type*} [Fintype K] (pt : K → E) (hN : ∀ k, 0 < Nk F h χ (pt k))
    (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, (‖Pkl F h χ (pt k) (pt l)‖ / Real.sqrt (Nk F h χ (pt k) * Nk F h χ (pt l))) ^ 2 ≤ g0 + η')
    (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    GaussianLean.R1.TraceLowerBound ((ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) ν η
      (((gridCovC h F J)⁻¹ * gridCovC h (fun ω => s ω * F ω) J * (gridCovC h F J)⁻¹ *
        gridCovC h (fun ω => s ω * F ω) J).trace).re
      (fun k => sQ F s h χ (pt k) / Nk F h χ (pt k)) := by
  have hFi := integrableOn_F hF h
  have hsFi : IntegrableOn (fun ω => s ω * F ω) (Ch h) :=
    hFi.bdd_mul (c := Sinf) hs.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hsinf ω)
  set Sig := gridCovC h F J
  set Sig' := gridCovC h (fun ω => s ω * F ω) J
  have hSig : Sig.PosDef := gridCovC_posDef hh hF.pos hFi J
  have hSig' : Sig'ᴴ = Sig' := gridCovC_isHermitian h _ J
  set r : K → ℂ := fun k => (((Real.sqrt (Nk F h χ (pt k)))⁻¹ : ℝ) : ℂ)
  set b : K → J → ℂ := fun k => r k • gridVecJ h χ J (pt k)
  have hrr : ∀ k l, star (r k) * r l = (((Real.sqrt (Nk F h χ (pt k) * Nk F h χ (pt l)))⁻¹ : ℝ) : ℂ) := by
    intro k l
    simp only [r, Complex.star_def, Complex.conj_ofReal]
    rw [Real.sqrt_mul (hN k).le, mul_inv]; push_cast; ring
  have hG : ∀ k l, star (b k) ⬝ᵥ Sig *ᵥ b l =
      (((Real.sqrt (Nk F h χ (pt k) * Nk F h χ (pt l)))⁻¹ : ℝ) : ℂ) * Pkl F h χ (pt k) (pt l) := by
    intro k l
    simp only [b]
    rw [star_smul_dot_mulVec_smul, hrr, quad_gridCovC_gridVec hFi hJ]
  have hrow' : ∀ k, ∑ l, ‖star (b k) ⬝ᵥ Sig *ᵥ b l‖ ^ 2 ≤ g0 + η' := by
    intro k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (hrow k)
    rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      div_eq_inv_mul]
  have key := GaussianLean.R1.traceLowerBound_whiten Sig Sig' hSig hSig' b g0 η' hg0 hη' hrow' ν hν η hη
  have hσ : (fun k => (star (b k) ⬝ᵥ Sig' *ᵥ b k).re) = fun k => sQ F s h χ (pt k) / Nk F h χ (pt k) := by
    funext k
    simp only [b]
    rw [star_smul_dot_mulVec_smul, hrr, quad_gridCovC_gridVec_s hsFi hJ, ← Complex.ofReal_mul,
      Complex.ofReal_re, Real.sqrt_mul_self (hN k).le, inv_mul_eq_div]
  rw [hσ] at key
  exact key

/-- `∫χ^p > 0` for a nonzero taper and even `p = 2j`, `j ≥ 1`. -/
lemma integral_taper_pow_pos {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (hev : Even p) : 0 < ∫ x, χ x ^ p := by
  obtain ⟨x, hx⟩ := hne
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (hχ.smooth.continuous.pow p)
    (hχ.compact.comp_left (g := fun y : ℝ => y ^ p) (zero_pow hp)) (fun y => hev.pow_nonneg (χ y))
    (pow_ne_zero p hx)

/-- **`lem:pc-lower` (Lower bound on grids), with the grid realization of Construction 1.** Under (i)–(iv)
(`GridHyp`) and (ii) (`GridGrad`) for the folded densities `F_h`, a taper `χ ≢ 0` supported in a cube of side `L`
(cells of `Λ = aℤ^d`, `a = 2π/L`, `r_L = √d a`), an envelope system `(M^h_a, Δ_{aa})` and `C₂ ≥ 0`:
there is `C` (the `δ`-coefficient, **uniform in `δ`**: quantified before `δ`, round-28 merge, as in the paper where `C`
depends only on the envelope system, `q`, `C₂`), and for every `δ ∈ (0,¼]` a `C_τ`, for every `M` a `C_M`, and for every `R ≥ 1`, `η ∈ (0,1]`, `η' > 0` a
radius `ρ₀` and `ε_h → 0` with the following for small `h`. For `ρ ≥ max{ρ₀, 2R, 2r_L}`, a finite design `J ⊂ ℤ^d`
outside which `χ` vanishes on the grid (`χ` supported in `D`, `J = {j : hj ∈ D}`), `v`, and `s` measurable with
`|s| ≤ C₂m̄_v`, `|s| ≤ ‖s‖_∞`, `s` differentiable within `{ω ∈ C_h : |ω| ≥ 1}` with `|∇s| ≤ C₂m̄_vm₁` there:
`c{(1-η)∫_{C_h}s² - (Cδ + C_τη⁻¹τ'²_{R,A} + ε_h)|v|² - (1+C₂²)∫_{C_h∩B(0,ρ+r_L)}(s²+m̄_v²)
 - 3η⁻¹a^d#K C_M²‖s‖²_∞h^{2M}} ≤ Re tr(Σ⁻¹Σ'Σ⁻¹Σ')`
with `Σ = Σ[F_h]`, `Σ' = Σ[sF_h]` on `J` (`gridCovC`), `K = Λ ∩ C_h^δ \ B(0,ρ)` and
`c = a^{-d}g₀⁻¹(1+η'/g₀)⁻¹`, `g₀ = L^d∫χ⁴/(∫χ²)²` (so `a^{-d}g₀⁻¹ = (2π)^{-d}(∫χ²)²/∫χ⁴ = c_χ`). -/
theorem pc_lower_construction1 {F : ℝ → E → ℝ} {β Cf c0 CI Cg : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ Cδ, 0 ≤ Cδ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R η η' : ℝ), 1 ≤ R → 0 < η → η ≤ 1 → 0 < η' →
      ∃ ρ0 : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ), ρ0 ≤ ρ → 2 * R ≤ ρ → 2 * (√d * (2 * π / L)) ≤ ρ →
      ∀ (J : Finset (Fin d → ℤ)), (∀ m, m ∉ J → χ (hs n • zE m) = 0) →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (s' : E → E →L[ℝ] ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖}, HasFDerivWithinAt s (s' y) {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖} y) →
          (∀ y ∈ {ω : E | ω ∈ Ch (hs n) ∧ 1 ≤ ‖ω‖},
            ‖s' y‖ ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v y * mEnv (hs n) 1 (WithLp.ofLp y)) →
          ((2 * π / L) ^ d)⁻¹ * (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2)⁻¹ *
              (1 + η' / (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2))⁻¹ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * (2 * π / L)),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * ((2 * π / L) ^ d * (boxIdx d (2 * π / L) ρ ((1 - δ) * π / hs n)).card *
                (CM * Sinf * hs n ^ Mx) ^ 2))) ≤
          (((gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J *
            (gridCovC (hs n) (F (hs n)) J)⁻¹ * gridCovC (hs n) (fun ω => s ω * F (hs n) ω) J).trace).re := by
  set aL := 2 * π / L with haL
  have haL0 : 0 < aL := by positivity
  set g0 := L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 with hg0def
  have hg0 : 0 < g0 := by
    have h4 := integral_taper_pow_pos hχ hne (p := 4) (by norm_num) (by decide)
    have h2 := integral_taper_pow_pos hχ hne (p := 2) (by norm_num) (by decide)
    positivity
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower_cells_grad hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 => ?_⟩
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ hδ4 aL haL0
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R η η' hR hη hη1 hη' => ?_⟩
  obtain ⟨ρ0, h3, hh3, H3'⟩ := taper_three hF hg hχ hne hδ (by linarith) a0 hL hsupp η' hη'
  obtain ⟨cl, hcl, hl0, hhl0, Hlow⟩ := taper_lower hF hχ hne hδ (by linarith)
  obtain ⟨ε, hε, H4⟩ := H3 R η hR hη hη1
  refine ⟨ρ0, ε, hε, ?_⟩
  filter_upwards [H4, hlim.eventually (ge_mem_nhds hh3), hlim.eventually (ge_mem_nhds hhl0),
    hlim.eventually (ge_mem_nhds one_pos)] with n hn hn3 hnl hn1
  intro ρ hρ0 hρR hρr J hJ v s s' Sinf hs_meas hsm hsinf hd hb
  set h := hs n
  have hh := hpos n
  set T := (1 - δ) * π / h
  have hmem : ∀ m ∈ boxIdx d aL ρ T, lcPt d aL m ∈ Chd h δ ∧ ρ ≤ ‖lcPt d aL m‖ := fun m hm =>
    (mem_boxIdx haL0 m).1 hm
  have hlat : ∀ m, lat L m = lcPt d aL m := fun m => rfl
  have hN : ∀ k : ↥(boxIdx d aL ρ T), 0 < Nk (F h) h χ (lcPt d aL k.1) := fun k =>
    lt_of_lt_of_le (mul_pos hcl ((hF.ratio h hh hn1).pos _)) (Hlow h hh hnl _ (hmem k.1 k.2).1)
  have hrow : ∀ k : ↥(boxIdx d aL ρ T), ∑ l : ↥(boxIdx d aL ρ T),
      (‖Pkl (F h) h χ (lcPt d aL k.1) (lcPt d aL l.1)‖ /
        Real.sqrt (Nk (F h) h χ (lcPt d aL k.1) * Nk (F h) h χ (lcPt d aL l.1))) ^ 2 ≤ g0 + η' := by
    intro k
    have := H3' h hh hn3 k.1 (by rw [hlat]; exact (hmem k.1 k.2).1)
      (by rw [hlat]; exact hρ0.trans (hmem k.1 k.2).2) (boxIdx d aL ρ T)
      (fun m hm => by rw [hlat]; exact (hmem m hm).1)
    simp only [hlat] at this
    rw [← Finset.sum_coe_sort (boxIdx d aL ρ T)] at this
    exact this
  have hTr := traceLowerBound_construction1 (K := ↥(boxIdx d aL ρ T)) (F := F h) (χ := χ) (J := J)
    (hF.ratio h hh hn1) hh hJ hs_meas hsinf (fun k => lcPt d aL k.1) hN g0 η' hg0 hη'.le hrow (aL ^ d)
    (pow_pos haL0 d) η hη
  have := hn ρ hρR hρr (fun k => sQ (F h) s h χ (lcPt d aL k.1) / Nk (F h) h χ (lcPt d aL k.1))
    (((aL ^ d)⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) _ (by positivity) v s s' Sinf hs_meas hsm hsinf hd hb
    (fun k => rfl) hTr
  exact this

end MLEJets.PcLower
