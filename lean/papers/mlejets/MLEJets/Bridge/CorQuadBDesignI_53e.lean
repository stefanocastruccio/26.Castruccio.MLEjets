import Mathlib
import MLEJets.Bridge.CorQuadDesignIAe_53e
import MLEJets.DesignsPaperF5

/-!
# `cor:quad`(b), design (I): `(I_n)_{jj}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}` almost surely

Main-text `cor:quad`(b), last sentence ("On design (I), almost surely, `(I_n)_{jj}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`"),
for the concrete continuous-path estimator's variance `V_j = κ_χ G_j/D_{N,jj}` (`N = h^{-a}`, `h = n^{-1/d}`) and the
Fisher information `I_n` of the paper's family (`designs_paper_F5`, data `P1CovData`) on the **random** i.i.d. design
`T_n = {t₁, …, t_n}` (`ρ^{⊗ℕ}`): `designs_paper_F5`(ii) gives `log (I_n)_{jj}/log n → 1 - 2γ_j/d` under `ass:design`,
which holds almost surely (`ae_assDesign_53e`); `contV_equiv_53b` gives `V_j ∼ K N^{-(d-2γ_j)}`; `quad_c_iid`
concludes.

* **`cor_quad_b_designI_ae_53e`**.

The model data `C₀` carry a design field; the random design is substituted for it (`withDesign_53e`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The model data with the design `x` (of `n` points at stage `n`) in place of the design of `C₀`. -/
def withDesign_53e {q : ℕ} {N : Type*} (C₀ : MLEJets.Bridge.P1CovData q N d) (x : ∀ n, Fin n → E) :
    MLEJets.Bridge.P1CovData q N d :=
  { C₀ with K := fun n => n, x := x }

/-- **`cor:quad`(b), design (I), almost surely**: `log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`. -/
theorem cor_quad_b_designI_ae_53e {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    -- the random design (I)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- the family (`designs_paper_F5`), coordinate `bI` of order `γ_j`
    {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {s : Fin q → E → ℝ} {γI Acoef : Fin q → ℝ}
    (C₀ : MLEJets.Bridge.P1CovData q N d) {βI : ℝ} (hE : Part1Lower.AssEllipP d C₀.f0 βI)
    (hS : Part1Lower.AssScoreRegjet d q C₀.f0 s γI Acoef) (hpos : ∀ n u η ω, 0 < C₀.F n u η ω)
    (hFeven : ∀ n u ω, C₀.F n u C₀.η0 (-ω) = C₀.F n u C₀.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C₀.F n (t • Pi.single b 1) C₀.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {δU Cs : ℝ} (hδU : 0 < δU)
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δU → ∀ ω,
      HasFDerivAt (fun v => C₀.F n v C₀.η0 ω / C₀.f0 ω - 1) (DrE n u C₀.η0 ω) u)
    (hscb : ∀ n a (t : ℝ), |t| < δU → ∀ ω,
      |DrE n (t • Pi.single a 1) C₀.η0 ω (Pi.single a 1)| * C₀.f0 ω ≤ Cs * C₀.F n (t • Pi.single a 1) C₀.η0 ω)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1) (bI : Fin q) (hγb : γI bI = γ j) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      Tendsto (fun n : ℕ => Real.log
          (((withDesign_53e C₀ fun n => firstN_53e n Θ).toCovData hx hpos DrE).info n C₀.η0 bI bI * V n) /
            Real.log n) atTop (𝓝 ((1 - a) * (1 - 2 * γ j / d))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  -- `V_j ∼ K N^{-(d-2γ_j)}` with `N = n^{a/d}`
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 (tendsto_hIid_53e hd) j hj hDvol heff hV
  have hVeq : V ~[atTop] fun n : ℕ => K * ((n : ℝ) ^ (a / d)) ^ (-((d : ℝ) - 2 * γ j)) := by
    refine hV'.congr_right (Eventually.of_forall fun n => ?_)
    simp only [K]
    rw [← rpow_mul (Nat.cast_nonneg n), show -(1 / (d : ℝ)) * -a = a / d by field_simp]
  -- the a.s. good designs
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd hDb hc hlow))
  filter_upwards [hgood] with Θ hΘ
  obtain ⟨hx, hxD, hdes⟩ := hΘ
  refine ⟨hx, ?_⟩
  set C := withDesign_53e C₀ fun n => firstN_53e n Θ
  obtain ⟨-, -, -, -, -, hint, -⟩ := Part1Lower.designs_paper_F5 (C := C) hd hE hS hx hpos hFeven hsD hδU hC1 hscb
    hDb hfr hvol (fun n => rfl) hxD τ hτ
  have hb : γI bI < (d : ℝ) / 2 := by rw [hγb]; exact hj
  have hlim := (hint hdes bI hb).1
  rw [hγb] at hlim
  -- `(I_n)_{bb} > 0` eventually
  have hc0 : 0 < 1 - 2 * γ j / (d : ℝ) := by
    rw [sub_pos, div_lt_one hdR]; linarith
  have hIpos : ∀ᶠ n : ℕ in atTop, 0 < (C.toCovData hx hpos DrE).info n C.η0 bI bI := by
    filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hc0)), eventually_gt_atTop 1] with n hn hn1
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hlog : 0 < Real.log ((C.toCovData hx hpos DrE).info n C.η0 bI bI) := by
      have h1 := (lt_div_iff₀ hl).1 hn
      have h2 := mul_pos (half_pos hc0) hl
      linarith
    have hnn : 0 ≤ (C.toCovData hx hpos DrE).info n C.η0 bI bI :=
      (MLEJets.Bridge.CovData.info_posSemidef _ n _).diag_nonneg
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hlog; exact absurd hlog (lt_irrefl 0)
  exact MLEJets.Quad.quad_c_iid hdR hKpos hIpos hlim hVeq

end MLEJets.QuadCoupR53e
