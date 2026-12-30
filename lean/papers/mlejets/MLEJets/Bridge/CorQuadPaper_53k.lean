import Mathlib
import MLEJets.Bridge.CorQuadATauOnly_53k
import MLEJets.Bridge.CorQuadBFamilyDesignI_53k
import MLEJets.Bridge.CorQuadBDesignINl_53k
import MLEJets.Bridge.CorQuadMLDesignI_53i
import MLEJets.Bridge.CorQuadStratFull_53i
import MLEJets.Bridge.CorQuadConditional_53e
import MLEJets.Bridge.CorQuadStratConditional_53i
import MLEJets.Bridge.CorQuadBStratLower_53i

/-!
# `cor:quad` assembled

Paper: `supp/part1.tex` l.867, Corollary `cor:quad` (proof: `prop:quad`(a)–(c) and the designs step).

* `V_clauses_J1_53k`, `V_clause_tau_53k`: "its asymptotic variance `V_j` … is of order `N^{-(d-2γ_j)}`
  (`1/log N` if `γ_j = d/2`), with an explicit constant": `V₀ ∼ 2(2π)^d/(|D̄| eff |B₁| N^d)`,
  `V₁ ∼ 2(2π)^d/(|D̄| eff ‖ẽ₁‖² a log(1/h))` (and `contV_equiv_53b` for `γ_j < d/2`, used in (b));
  `V_clause_boundary_53k`: a boundary coordinate of any jet, `V_j ∼ 2(2π)^d G_j/(|D̄| eff e_j a log(1/h))`.
* **`cor_quad_paper_53k`**: the whole corollary in the setting of (a) with one boundary coefficient (`J = 1`,
  `γ₁ = d/2`), both designs, every clause: the continuous modification; the limit of Theorem 3 with
  `N = h^{-a}` on both designs; the limit conditionally on the design on both designs; the variance clause on both
  designs; (a) on design (I) almost surely and on design (II) for every realisation: the two
  information–variance products and the efficiency of maximum likelihood (on design (II) directly on the
  stratified designs, `ml_efficient_strat_direct_53k`).
* **`cor_quad_paper_tau_53k`**: the same in the setting of (a) without boundary coefficient (`J = 0`, jet `τ`).
* **`cor_quad_paper_b_53k`**: (b) for a coordinate of order `γ_j < d/2`, any jet: the limit and the conditional
  limit on both designs, the variance clause, `(I_n)_{jj} ≤ Cn^{1-2γ_j/d}` for every design,
  `(I_n)_{jj}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on (I) and (II), on (II) under `cor:verify`(d) the exact order of
  `I^eff_n(θ_j)V_j` and maximum likelihood, on (I) almost surely `(I_n)_{jj}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}` —
  all for **one** model (`Pe`, the extension of `P`; F3 closed by `CorQuadBFamilyDesignI_53k`), from the paper's
  hypotheses of (b) (no `ass:regjet`: `CorQuadBDesignINl_53k`).

The limit law is constructed (`Z = id` under `N(0, μ₀²κ_χG⁻¹)`), and so is the continuous modification `Y'`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.StratMLR53k

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The variance clause for `J = 1`, `γ₁ = d/2`** (any index, `N = h^{-a}`): `V₀ ∼ 2(2π)^d/(|D̄| eff |B₁| N^d)`
and `V₁ ∼ 2(2π)^d/(|D̄| eff ‖ẽ₁‖² a log(1/h))` (`= 2(2π)^d/(|D̄| eff ‖ẽ₁‖² log N)`). -/
theorem V_clauses_J1_53k {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR)
    (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2) (hγR : (d : ℝ) / 2 < γR)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff) {V0 V1 : ι → ℝ}
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) :
    V0 ~[l] (fun i => 2 * (2 * π) ^ (d : ℝ) /
        (Dvol * eff * (volume : Measure E).real (ball 0 1) * (h i ^ (-a)) ^ (d : ℝ))) ∧
    V1 ~[l] (fun i => 2 * (2 * π) ^ (d : ℝ) / (Dvol * eff * sphNormSq_53e e 1 * (a * Real.log (1 / h i)))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hB1 : 0 < ballConst_53b e γ :=
    integral_profC_sq_pos_52s HV HC.e_even hd 0 (by rw [hγ0]; linarith) (HC.e_ne 0)
  have hD0 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) ~[l] fun i =>
      1 / 2 * ((d : ℝ) * ballConst_53b e γ) * (L / (2 * π)) ^ (d : ℝ) * (h i ^ (-a)) ^ ((d : ℝ) - 2 * 0) /
        ((d : ℝ) - 2 * 0) :=
    (contD_zero_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK (b := b) (K₀ := K₀) ha0
      hh).congr_right (Eventually.of_forall fun i => by simp only [rpow_natCast, ballConst_53b])
  have h0 : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hNpos : ∀ᶠ i in l, 0 < h i ^ (-a) := h0.mono fun i hi => rpow_pos_of_pos hi _
  have H0 := MLEJets.Quad.quad_V0 hdR hB1 hL hDvol heff hNpos hD0 hV0
  rw [ballConst_eq_53e hd HC.e0_pos hγ0, volReal_closedBall_eq_ball_53e hd] at H0
  have hX : 0 < (L / (2 * π)) ^ (d : ℝ) := by positivity
  have hC1 := bdConst_pos_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK (K₀ := K₀) HC.e_ne 1 hγ1
  have he1 : 0 < e1Const_53b d L e := by unfold e1Const_53b; positivity
  have hhb : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh (Ioo_mem_nhdsGT one_pos)
  have hD1 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) ~[l] fun i =>
      1 / 2 * e1Const_53b d L e * (L / (2 * π)) ^ (d : ℝ) * Real.log (h i ^ (-a)) :=
    (contD_boundary_equiv_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK HC.e_ne 1 hγ1 ha0 hh).congr_right
      (Eventually.of_forall fun i => by unfold e1Const_53b; field_simp)
  have H1 := MLEJets.Quad.quad_V_boundary ha0 he1 hL hDvol heff hhb (fun i => rfl) hD1 hV1
  rw [e1Const_eq_53e hd hL] at H1
  exact ⟨H0, H1⟩

/-- **The variance clause for a boundary coordinate of any jet** (`γ_j = d/2`, any `J`):
`V_j ∼ 2(2π)^d/(|D̄| eff ‖ẽ_j‖² a log(1/h))`, i.e. of order `1/log N`. The constant is `e_j := 2C_j/(L/2π)^d`
(`bdConst_53b`), which is `‖ẽ_j‖²` for `J = 1` (`e1Const_eq_53e`). -/
theorem V_clause_boundary_53k {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
    {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR)
    (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j = d / 2)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff) {V : ι → ℝ}
    (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j) :
    V ~[l] (fun i => 2 * (2 * π) ^ (d : ℝ) * Gj /
      (Dvol * eff * (2 * bdConst_53b d L e j / (L / (2 * π)) ^ (d : ℝ)) * (a * Real.log (1 / h i)))) := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hX : 0 < (L / (2 * π)) ^ (d : ℝ) := by positivity
  have hCj := bdConst_pos_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK (K₀ := K₀) HC.e_ne j hj
  set ej := 2 * bdConst_53b d L e j / (L / (2 * π)) ^ (d : ℝ)
  have hej : 0 < ej := by positivity
  have hhb : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh (Ioo_mem_nhdsGT one_pos)
  have hD1 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j) ~[l] fun i =>
      1 / 2 * ej * (L / (2 * π)) ^ (d : ℝ) * Real.log (h i ^ (-a)) :=
    (contD_boundary_equiv_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK HC.e_ne j hj ha0 hh).congr_right
      (Eventually.of_forall fun i => by simp only [ej]; field_simp)
  -- `V = Gj · V'` with `V'` of the form of `quad_V_boundary`
  set V' : ι → ℝ := fun i => L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) j
  have H1 := MLEJets.Quad.quad_V_boundary (V := V') ha0 hej hL hDvol heff hhb (fun i => rfl) hD1 (fun i => rfl)
  have hVV : V = fun i => Gj * V' i := funext fun i => by rw [hV]; simp only [V']; ring
  rw [hVV]
  refine (IsEquivalent.refl.mul H1).congr_right (Eventually.of_forall fun i => ?_)
  simp only [Pi.mul_apply]
  ring

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, the whole corollary, setting (a) with one boundary coefficient** (`J = 1`, `γ₁ = d/2`, no nuisance
coordinates, `ass:L` in `(τ, θ₁)` with `σ₁ = ẽ₁`), designs (I) and (II), from the paper's assumptions only:

* a continuous modification `Y'` of the field exists (the estimator is computed from its path);
* (limit) on both designs, `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z`, `Z ∼ N(0, μ₀²κ_χG⁻¹)`, i.e. `N(0, κ_χG⁻¹)`
  (the limit of Theorem 3 with `N = h^{-a}`);
* (conditionally on the design) on both designs, `P(‖D_N^{1/2}(μ̂^T - μ̂)‖ ≥ ε | T) → 0` in probability;
* (variances) `V₀ ∼ 2(2π)^d/(|D̄| eff |B₁| N^d)`, `V₁ ∼ 2(2π)^d/(|D̄| eff ‖ẽ₁‖² log N)` on both designs;
* (a), design (I), almost surely: `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff |B₁|)·n/N^d`, `I^eff_n(θ₁)V₁ → 1/(a eff)`,
  and maximum likelihood is efficient (`thm:main1`(b));
* (a), design (II), every realisation: the same two products (`n = #cells`), and maximum likelihood is efficient
  on the model built on the stratified designs themselves. -/
theorem cor_quad_paper_53k {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Assumptions A–C of Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    -- the taper and the band
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    -- the domain, `χ ∈ C_c^∞(D°)`
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    -- design (I): i.i.d. points with density `p ≥ p₀` where `χ ≠ 0`, `ρ` supported on `D`, `ρ ≥ c·vol` on `D`
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- design (II): cell sizes `h_m → 0`
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family (`ass:L` in the coordinates `τ`, `θ₁`), `σ₁ = ẽ₁`, no nuisance coordinates
    (P : P1ScoreLocal' 2 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 2 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin 1 → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the band exponents and the variances `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`, `κ_χ = L^d/(|D̄| eff)`
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {eff : ℝ} (heff : 0 < eff)
    {V0I V1I V0II V1II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1I : ∀ n : ℕ, V1I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1)
    (hV0II : ∀ m, V0II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0)
    (hV1II : ∀ m, V1II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 1) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- the limit, design (I)
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    -- the limit, design (II)
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    -- also conditionally on the design, (I) and (II)
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- the variances, (I) and (II)
    (V0I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
      V1I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aI * Real.log (1 / (n : ℝ) ^ (-(1 / (d : ℝ)))))))) ∧
    (V0II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (h m ^ (-aII)) ^ (d : ℝ))) ∧
      V1II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        sphNormSq_53e e 1 * (aII * Real.log (1 / h m))))) ∧
    -- (a), design (I), almost surely
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
      let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
        (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
        (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0I n) ~[atTop]
          (fun n : ℕ => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
        Tendsto (fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 1 1 * V1I n) atTop (𝓝 (1 / (aI * eff)))) ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- (a), design (II), every realisation: the information–variance products
    (∀ Θ : StratSpace_53i D h, ∀ hΘ : (∀ i (j : ↥(cellsF_53i D (h i))), Θ i j ∈ cube (h i) j.1),
      (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 0 0 * V0II m)
        ~[atTop] (fun m => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((stratCells_53i D (h m)).ncard / (h m ^ (-aII)) ^ (d : ℝ))) ∧
      Tendsto (fun m => 1 / (designInfo_53i Pe (stratDesign_53i D (h m) (realize_53i Θ m))
          (stratInj_53i hDb hhpos (realize_mem_53i hDb hhpos hΘ) m))⁻¹ 1 1 * V1II m) atTop
        (𝓝 (1 / (aII * eff)))) ∧
    -- (a), design (II), every realisation: maximum likelihood on the stratified designs
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) := by
  intro S Pe
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  -- the continuous modification
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfb ω).1
  obtain ⟨Y', hYcont, hm, hmod⟩ := exists_contMod_specMeasure_52x hd hβd (fun ω => (hfb ω).2) hf0 HAB.meas
  -- the limit law
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) := HasLaw.id
  -- design (I), (a)
  have hI := cor_quad_a_designI_ml_53i HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hfr hvol
    hD hρac hρD hc hlow P hR hΘb hΘU hC2 hu hγ0P hγP hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hσe hH hHR
    hHc hHv hη₀ hint hηs hZ haI0 haI heff hV0I hV1I
  -- design (II), (a): the family `Pe`
  set Dr := P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU (mem_of_mem_nhds (box_nhds hΘb))
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P1ScoreLocal'.ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := P1ScoreLocal'.ret_ℓ_truth_q P Dr hR
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hII := cor_quad_a_strat_full_53i HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hfr
    hvol hsupp Pe (fun ω => (hsc 0 ω).trans (hu ω)) hγ0P hγP (fun j => by rw [hscf]; exact hdiff j)
    (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) hσe hh hhpos hZ haII0 haII heff hV0II hV1II
  -- the variances
  have hVI := V_clauses_J1_53k HC HAB hd hβd hγ0 hγ1 hγR hχ hχ0 hL hK haI0 (tendsto_hIid_53e hd) hvol heff
    hV0I hV1I
  have hVII := V_clauses_J1_53k HC HAB hd hβd hγ0 hγ1 hγR hχ hχ0 hL hK haII0 hh hvol heff hV0II hV1II
  refine ⟨Y', hYcont, hm, hmod, hI.1, hII.1.1, ?_, ?_, hVI, hVII, hI.2, hII.2, ?_⟩
  · exact cor_quad_conditional_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD
      haI0 haI
  · exact cor_quad_conditional_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb
      hsupp hh hhpos haII0 haII
  · intro T hT
    obtain ⟨m₀, hm₀, hrest⟩ := ml_efficient_strat_direct_53k P hR hd hΘb hΘU hC2 hDb hfr hvol hu hγ0P hγP hdiff
      hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs hh hhpos T hT
    exact ⟨m₀, hm₀, hrest.2⟩

/-- **The variance clause for `J = 0`**: `V₀ ∼ 2(2π)^d/(|D̄| eff |B₁| N^d)`. -/
theorem V_clause_tau_53k {b e : Fin 1 → E → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff) {V0 : ι → ℝ}
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) :
    V0 ~[l] (fun i => 2 * (2 * π) ^ (d : ℝ) /
        (Dvol * eff * (volume : Measure E).real (ball 0 1) * (h i ^ (-a)) ^ (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hR : ∀ j, γ j < γR := fun j => by rw [Subsingleton.elim j 0, hγ0]; linarith
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hB1 : 0 < ballConst_53b e γ :=
    integral_profC_sq_pos_52s HV HC.e_even hd 0 (by rw [hγ0]; linarith) (HC.e_ne 0)
  have hD0 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) ~[l] fun i =>
      1 / 2 * ((d : ℝ) * ballConst_53b e γ) * (L / (2 * π)) ^ (d : ℝ) * (h i ^ (-a)) ^ ((d : ℝ) - 2 * 0) /
        ((d : ℝ) - 2 * 0) :=
    (contD_zero_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK (b := b) (K₀ := K₀) ha0
      hh).congr_right (Eventually.of_forall fun i => by simp only [rpow_natCast, ballConst_53b])
  have h0 : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hNpos : ∀ᶠ i in l, 0 < h i ^ (-a) := h0.mono fun i hi => rpow_pos_of_pos hi _
  have H0 := MLEJets.Quad.quad_V0 hdR hB1 hL hDvol heff hNpos hD0 hV0
  rwa [ballConst_eq_53e hd HC.e0_pos hγ0, volReal_closedBall_eq_ball_53e hd] at H0

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, the whole corollary, setting (a) without boundary coefficient** (`J = 0`: the jet is `τ`; no
nuisance coordinates; `ass:L` for the scale family `f = e^τg`), designs (I) and (II), from the paper's assumptions
only: the continuous modification; the limit on both designs; the limit conditionally on the design; the variance
clause; (a) on design (I) almost surely and on design (II) for every realisation: `I^eff_n(τ) = n/2`,
`I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff |B₁|)·n/N^d`, `ass:info`, `ass:ident` and the efficiency of maximum likelihood
(no condition on the design is needed). -/
theorem cor_quad_paper_tau_53k {f χ : E → ℝ} {b e : Fin 1 → E → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (P : P1ScoreLocal' 1 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 1 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {eff : ℝ} (heff : 0 < eff) {V0I V0II : ℕ → ℝ}
    (hV0I : ∀ n : ℕ, V0I n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV0II : ∀ m, V0II m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) 0) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin 1) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    V0I ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ))) ∧
    V0II ~[atTop] (fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff *
        (volume : Measure E).real (ball 0 1) * (h m ^ (-aII)) ^ (d : ℝ))) ∧
    (∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
      let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
      let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
        (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
        (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
        (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (∀ n, 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 = (n : ℝ) / 2) ∧
      ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0I n) ~[atTop]
          (fun n : ℕ => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      (∀ m, 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 = (K m : ℝ) / 2) ∧
      ((fun m => 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 * V0II (m + m₀)) ~[atTop]
          (fun m => (2 * π) ^ (d : ℝ) /
            ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
            ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)))) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 1 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) := by
  intro S Pe
  have := nontrivial_freq_53e hd
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    rw [Subsingleton.elim j 0, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfb ω).1
  obtain ⟨Y', hYcont, hm, hmod⟩ := exists_contMod_specMeasure_52x hd hβd (fun ω => (hfb ω).2) hf0 HAB.meas
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) := HasLaw.id
  have hI := cor_quad_a_tau_only_designI_53k HC HAB hd hβd hγ0 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hvol
    hD hρac hρD P hR hΘb hΘU hC2 hu hγ0P g hfac hH hHR hHc hHv hη₀ hint hηs hZ haI0 haI heff hV0I
  have hII := cor_quad_a_tau_only_strat_53k HC HAB hd hβd hγ0 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hfr
    hvol hsupp hh hhpos P hR hΘb hΘU hC2 hu hγ0P g hfac hH hHR hHc hHv hη₀ hint hηs hZ haII0 haII heff hV0II
  refine ⟨Y', hYcont, hm, hmod, hI.1, hII.1.1, ?_, ?_,
    V_clause_tau_53k HC hd hβd hγ0 hγR hχ hχ0 hL hK haI0 (tendsto_hIid_53e hd) hvol heff hV0I,
    V_clause_tau_53k HC hd hβd hγ0 hγR hχ hχ0 hL hK haII0 hh hvol heff hV0II, hI.2, hII.2⟩
  · exact cor_quad_conditional_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD
      haI0 haI
  · exact cor_quad_conditional_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb
      hsupp hh hhpos haII0 haII

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, the whole corollary, setting (b)** (a coordinate `θ_b` of order `γ_j < d/2`, any jet, no nuisance
coordinates, `f = e^τg_θ`), designs (I) and (II), all clauses for **one** model `Pe` (the extension of `P` on `Θ`):
the continuous modification; the limit and the conditional limit on both designs; `V_j ∼ K_j N^{-(d-2γ_j)}` with the
explicit constant; `(I_n)_{bb} ≤ Cn^{1-2γ_j/d}` for every design; `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on every
realisation of (I) and of (II); on (II), under the conditions of `cor:verify`(d), `c(n/N^d)^{p} ≤ I^eff_n(θ_b)V_j ≤
C(n/N^d)^{p}`, `ass:info`, `ass:ident` and maximum likelihood; on (I), almost surely,
`log((I_n)_{bb}V_j)/log n → (1-a)(1-2γ_j/d)`.

Hypotheses on the model, as in the paper: `P : P1ScoreLocal'` (`ass:ellip` at the truth, `ass:scorebounds`, `C²`),
no nuisance, `|∇_ω log f| ≤ Cw₁` at the truth (`hfd`, `hlog`), `ass:nlnondeg` (`hdiff`, `hgrad`, `hbl`, `hgr`), and
for the design-(II) exact order and maximum likelihood the conditions of `cor:verify`(d) (`Lω`, `Sω`, `hglob`).
No `ass:regjet` (the design-(I) clause uses `designs_ii_intermediate_nl_53k`). -/
theorem cor_quad_paper_b_53k {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- the family: `ass:ellip`, `ass:scorebounds` (`P : P1ScoreLocal'`, `C²`), no nuisance
    {q : ℕ} (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ a, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1))
    (hgrad : ∃ Cg : ℝ, ∀ a (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    -- `|∇_ω log f| ≤ Cw₁` at the truth
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    -- the conditions of `cor:verify`(d) (design (II): exact order and maximum likelihood)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the coordinate, the band exponents and the variance `V_j = κ_χ G_j/D_{N,jj}`
    (j : Fin (J + 1)) (hj : γ j < d / 2) (bI : Fin q) (hγb : P.γ bI = γ j)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {eff Gj : ℝ} (heff : 0 < eff) (hGj : 0 < Gj) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      (∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) ∧
    -- the limit and the conditional limit, both designs
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin (J + 1)) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- the variance `V_j ∼ K_j N^{-(d-2γ_j)}`, both designs
    (VI ~[atTop] fun n : ℕ => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) *
        (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    (VII ~[atTop] fun m => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) * (h m ^ (-aII)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    -- `(I_n)_{bb} ≤ C n^{1-2γ_j/d}` for every design
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)), (∀ n k, x n k ∈ D) →
      ∃ C, ∀ n, 1 ≤ K n → Pe.Iθ K x hx n bI bI ≤ C * (K n : ℝ) ^ (1 - 2 * Pe.γ bI / d)) ∧
    -- `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`, design (I), every realisation of distinct points of `D`
    (∀ Θ' : ℕ → E, ∀ hx : ∀ n, Function.Injective (firstN_53e n Θ'), (∀ n k, firstN_53e n Θ' k ∈ D) →
      ∃ C, ∀ᶠ n : ℕ in atTop, Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- the same, design (II), every realisation
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ C, ∀ᶠ m in atTop,
        designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m) bI bI * VII m ≤
          C * (((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- design (II), under `cor:verify`(d): exact order and maximum likelihood, every realisation
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun _ =>
        stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
      let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      (∃ c > (0 : ℝ), ∀ᶠ m in atTop,
        c * ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤ 1 / (M.I m)⁻¹ bI bI * VII (m + m₀)) ∧
      (∃ C : ℝ, ∀ᶠ m in atTop,
        1 / (M.I m)⁻¹ bI bI * VII (m + m₀) ≤ C * ((K m : ℝ) / (h (m + m₀) ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- design (I), almost surely: `(I_n)_{bb}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`
    (∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      Tendsto (fun n : ℕ => Real.log (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n) /
        Real.log n) atTop (𝓝 ((1 - aI) * (1 - 2 * γ j / d)))) := by
  intro S Pe
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hR' : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR'
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hfb ω).1
  obtain ⟨Y', hYcont, hm, hmod⟩ := exists_contMod_specMeasure_52x hd hβd (fun ω => (hfb ω).2) hf0 HAB.meas
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P1ScoreLocal'.ret_sc_q P Dr hR
  have hℓ : (fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    funext fun ω => by rw [P1ScoreLocal'.ret_ℓ_truth_q P Dr hR]
  have hγbe : Pe.γ bI = γ j := hγb
  have hd1 : 1 ≤ d := hd
  refine ⟨Y', hYcont, hm, hmod,
    quad_limit_designI_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hD hZ haI0 haI,
    (quad_limit_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hsupp hh hhpos
      hZ haII0 haII).1,
    cor_quad_conditional_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD haI0 haI,
    cor_quad_conditional_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb hsupp hh
      hhpos haII0 haII, ?_, ?_,
    fun K x hx hxD => info_upper_any_53i Pe hd hDb hx hxD bI (by rw [hγbe]; exact hj),
    fun Θ' hx hxD => cor_quad_b_upper_designI_fam_53i Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 j hj hvol
      heff hGj hVI hDb hx hxD bI hγbe,
    fun T hT => cor_quad_b_upper_strat_fam_53i Pe HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haII0 j hj hvol heff hGj
      hDb hfr hvol hh hhpos T hT hVII bI hγbe,
    fun T hT => cor_quad_b_strat_d_53i P hR hΘc hΘcv hΘU hΘ hd1 hC2 hDb hfr hvol hh hhpos T hT hγd hdiff hgrad hbl
      hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs HV HC.e_even HC.e_ne hχC hsC hχ0' hL hK haII0
      j hj hvol heff hGj hVII bI hγb, ?_⟩
  · have h1 := contV_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 (tendsto_hIid_53e hd) j hj hvol heff
      hVI
    rwa [ejConst_eq_53e hd j hj] at h1
  · have h1 := contV_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haII0 hh j hj hvol heff hVII
    rwa [ejConst_eq_53e hd j hj] at h1
  · have hfd' : Differentiable ℝ fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω) := by rw [hℓ]; exact hfd
    have hlog' : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) ω
        (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) := by
      have e : (fun ξ => Real.log (Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ξ))) =
          fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ)) := funext fun ξ => by
        rw [P1ScoreLocal'.ret_ℓ_truth_q P Dr hR]
      rw [e]; exact hlog
    obtain ⟨Cg, hCg⟩ := hgrad
    obtain ⟨cb, hcb, hblev⟩ := hbl
    have hscb : Pe.sc bI = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single bI 1) := funext (hsc bI)
    exact MLEJets.QuadMLR53k.cor_quad_b_designI_ae_nl_53k HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK haI0 j hj hvol
      heff hGj hVI hDb hfr hvol hρac hρD hc hlow Pe hfd' hlog' bI hγbe (by rw [hscb]; exact hdiff bI)
      (Cgr := Cg) (fun ω => by rw [hscb]; exact hCg bI ω)
      ⟨cb, hcb, hblev.mono fun K hK => by rw [hscb]; exact hK bI⟩

end MLEJets.StratMLR53k
