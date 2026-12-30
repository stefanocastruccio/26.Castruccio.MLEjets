import Mathlib
import MLEJets.Bridge.CorQuadBDesignI_53e
import MLEJets.Bridge.CorQuadBFamily_53i
import MLEJets.Bridge.P1CorVerifyA

/-!
# F3 closed: the two model formalisations of `cor:quad`(b) are one

The library has two records for the paper's model: the Part 1 data `P1CovData` (used by `designs_paper_F5` and by
53e's design-(I) a.s. log-limit `cor_quad_b_designI_ae_53e`), and the parametric family `P1ScoreFamily` /
`P1ScoreLocal'` of `cor:verify` (used by every design-(II) clause). The family **is** a `P1CovData`:
`P.cov K x Δ` (`f_{ϑ₀+Δₙu,η} = exp ℓ`, `f₀ = exp ℓ(ϑ₀,η₀)`), and its Fisher information is `P.Iθ` by definition.

* `cov_withDesign_53k`: substituting a design into the family's data is the family's data on that design;
* **`info_cov_eq_Iθ_53k`**: the information of the `P1CovData` record of the family on the design `x` is `P.Iθ`;
* `hsD_fam_53k`, `hscb_fam_53k`: the score-derivative hypotheses of `designs_paper_F5` for the family's record,
  from the family's own fields (`d1`, `locDom`);
* **`cor_quad_b_designI_ae_fam_53k`**: `cor:quad`(b), design (I), almost surely,
  `log((I_n)_{jj}V_j)/log n → (1-a)(1-2γ_j/d)` with **`I_n = P.Iθ`, the information of the family** — the same object
  as in the design-(II) clauses (`cor_quad_b_upper_strat_fam_53i`, `cor_quad_b_strat_d_53i`). The hypotheses on the
  model are `ass:ellip` and `ass:score`/`ass:regjet` at the truth for the family's own density and scores
  (`AssEllipP`, `AssScoreRegjet` with `f₀ = exp ℓ(ϑ₀,η₀)`, `s = P.sc`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadMLR53k

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.QuadCoupR53e
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {d q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Substituting a design into the family's record gives the family's record on that design. -/
lemma cov_withDesign_53k (P : P1ScoreFamily q N d) {K : ℕ → ℕ} (x₀ : ∀ n, Fin (K n) → E) (x : ∀ n, Fin n → E)
    (Δ : ℕ → Fin q → ℝ) : withDesign_53e (P.cov K x₀ Δ) x = P.cov (fun n => n) x Δ := rfl

/-- **The two formalisations agree**: the information of the `P1CovData` record of the family on the design `x`
(norming `Δ = 1`) is the family's Fisher information `P.Iθ`. -/
theorem info_cov_eq_Iθ_53k (P : P1ScoreFamily q N d) {K : ℕ → ℕ} (x₀ : ∀ n, Fin (K n) → E)
    (x : ∀ n, Fin n → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    ((withDesign_53e (P.cov K x₀ P1ScoreFamily.one) x).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE P1ScoreFamily.one)).info n
      (P.cov K x₀ P1ScoreFamily.one).η0 = P.Iθ (fun n => n) x hx n := rfl

/-- The derivative of `t ↦ log f_{ϑ₀+te_b,η₀}(ω)` at `0` is the score `s_b(ω)`. -/
lemma hsD_fam_53k (P : P1ScoreFamily q N d) {K : ℕ → ℕ} (x₀ : ∀ n, Fin (K n) → E) (n : ℕ) (b : Fin q) (ω : E) :
    HasDerivAt (fun t : ℝ => Real.log ((P.cov K x₀ P1ScoreFamily.one).F n (t • Pi.single b 1) (P.cov K x₀ P1ScoreFamily.one).η0 ω))
      (P.sc b ω) 0 := by
  have hp : ∀ t : ℝ, p3Loc P.θ0 (P1ScoreFamily.one n) (t • Pi.single b 1) = P.θ0 + t • (Pi.single b 1 : Fin q → ℝ) := fun t => by
    funext a; simp [p3Loc, P1ScoreFamily.one]
  have e : (fun t : ℝ => Real.log ((P.cov K x₀ P1ScoreFamily.one).F n (t • Pi.single b 1) (P.cov K x₀ P1ScoreFamily.one).η0 ω)) =
      fun t : ℝ => P.ℓ (P.θ0 + t • (Pi.single b 1 : Fin q → ℝ)) P.η0 ω := by
    funext t; simp only [cov, Real.log_exp, hp]
  rw [e]
  have hl : HasDerivAt (fun t : ℝ => P.θ0 + t • (Pi.single b 1 : Fin q → ℝ)) (Pi.single b 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single b 1 : Fin q → ℝ)).const_add P.θ0
  have h := (P.d1 P.θ0 P.η0 ω).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h

/-- The score bound `|∂_{u_a}r|f₀ ≤ C_s f_u` near the truth, from the family's local domination. -/
lemma hscb_fam_53k (P : P1ScoreFamily q N d) {K : ℕ → ℕ} (x₀ : ∀ n, Fin (K n) → E) :
    ∃ δU > 0, ∃ Cs : ℝ, ∀ n a (t : ℝ), |t| < δU → ∀ ω,
      |P.DrE P1ScoreFamily.one n (t • Pi.single a 1) (P.cov K x₀ P1ScoreFamily.one).η0 ω (Pi.single a 1)| * (P.cov K x₀ P1ScoreFamily.one).f0 ω ≤
        Cs * (P.cov K x₀ P1ScoreFamily.one).F n (t • Pi.single a 1) (P.cov K x₀ P1ScoreFamily.one).η0 ω := by
  obtain ⟨ε, hε, Kd, hK⟩ := P.locDom P.θ0 P.η0
  refine ⟨ε, hε, Kd, fun n a t ht ω => ?_⟩
  have hp : p3Loc P.θ0 (P1ScoreFamily.one n) (t • Pi.single a 1) = P.θ0 + t • (Pi.single a 1 : Fin q → ℝ) := by
    funext b; simp [p3Loc, P1ScoreFamily.one]
  have hmem : P.θ0 + t • (Pi.single a 1 : Fin q → ℝ) ∈ ball P.θ0 ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖(Pi.single a 1 : Fin q → ℝ)‖ ≤ |t| * 1 := by
          gcongr
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => by
            by_cases h : b = a <;> simp [h]
      _ < ε := by linarith
  have hD := (hK _ hmem ω).2 a
  rw [DrE_single, hp]
  simp only [cov, P1ScoreFamily.one, one_mul]
  have hf0 := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  have hF := Real.exp_pos (P.ℓ (P.θ0 + t • (Pi.single a 1 : Fin q → ℝ)) P.η0 ω)
  rw [abs_mul, abs_of_pos (div_pos hF hf0), div_mul_eq_mul_div, hp, div_mul_cancel₀ _ hf0.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right hD hF.le

/-- **`cor:quad`(b), design (I), almost surely, on the family model**: for `P : P1ScoreFamily` satisfying
`ass:ellip` and `ass:score`/`ass:regjet` at the truth (for its own density `exp ℓ(ϑ₀,η₀)` and scores `P.sc`), with
`s_τ ≡ 1` for a coordinate `τ`, and a coordinate `b` of order `γ_j < d/2`: for almost every i.i.d. design sequence,
`log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`, `I_n = P.Iθ` the Fisher information of the family on
`T_n = {t₁, …, t_n}`. -/
theorem cor_quad_b_designI_ae_fam_53k {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    (P : P1ScoreFamily q N d) {γI Acoef : Fin q → ℝ} {βI : ℝ}
    (hE : Part1Lower.AssEllipP d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) βI)
    (hS : Part1Lower.AssScoreRegjet d q (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) P.sc γI Acoef)
    (τ : Fin q) (hτ : ∀ ω, P.sc τ ω = 1) (bI : Fin q) (hγb : γI bI = γ j) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      Tendsto (fun n : ℕ => Real.log (P.Iθ (fun n => n) (fun n => firstN_53e n Θ) hx n bI bI * V n) /
        Real.log n) atTop (𝓝 ((1 - a) * (1 - 2 * γ j / d))) := by
  set x₀ : ∀ n, Fin n → E := fun _ _ => 0
  set C₀ := P.cov (fun n => n) x₀ P1ScoreFamily.one
  obtain ⟨δU, hδU, Cs, hscb⟩ := hscb_fam_53k P x₀
  have hpos : ∀ n u η ω, 0 < C₀.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hFeven : ∀ n u ω, C₀.F n u C₀.η0 (-ω) = C₀.F n u C₀.η0 ω := fun n u ω => by
    simp only [C₀, cov, P.even]
  have hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δU → ∀ ω,
      HasFDerivAt (fun v => C₀.F n v C₀.η0 ω / C₀.f0 ω - 1) (P.DrE P1ScoreFamily.one n u C₀.η0 ω) u :=
    fun n u _ ω => (P.hC2 (fun n => n) x₀ P1ScoreFamily.one n u P.η0 ω).1
  have h := cor_quad_b_designI_ae_53e HV he_even hne hχ hcs hχ0 hd hL hK ha0 j hj hDvol heff hGj hV hDb hfr hvol
    hρac hρD hc hlow C₀ hE hS hpos hFeven (fun n b ω => hsD_fam_53k P x₀ n b ω) hδU hC1 hscb τ hτ bI hγb
  filter_upwards [h] with Θ hΘ
  obtain ⟨hx, hlim⟩ := hΘ
  exact ⟨hx, hlim⟩

end MLEJets.QuadMLR53k
