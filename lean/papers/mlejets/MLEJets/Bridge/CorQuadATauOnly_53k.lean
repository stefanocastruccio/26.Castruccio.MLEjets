import Mathlib
import MLEJets.Bridge.StratMLDirect_53k
import MLEJets.Bridge.QuadLimitAll_53i
import MLEJets.Bridge.CorQuadContPath_53b
import MLEJets.Bridge.P1MainWitness

/-!
# `cor:quad`(a) when the jet is `τ` alone (`J = 0`), both designs

Paper: `supp/part1.tex`, Corollary `cor:quad`(a): "the jet consists of `τ` and **at most one** coefficient of the
boundary order". The case with one boundary coefficient (`J = 1`) is 53e/53i; this file treats the case without one
(`J = 0`): the jet is `τ = log μ₀` alone. By `cor:verify`(a), last sentence ("If `τ` is the only jet coordinate, no
condition on the design is needed: `Iₙ = n/2`"), maximum likelihood is efficient on **every** design.

* `inv_fin_one_53k`: `(A⁻¹)₀₀ = (A₀₀)⁻¹` for `1 × 1` matrices (so `I^eff(τ) = I_ττ`);
* **`tau_only_gen_53k`**: `cor:verify`(a), `τ` only, on designs of any sizes `K_n ≥ 1`, `K_n → ∞` (no
  `ass:design`): `I_ττ = K_n/2`, `ass:info`, `ass:ident`, `thm:main1`(b);
* **`quad_tau_IV_53k`**: the quadrature side for `J = 0`: if `I^eff(τ) ∼ n/2` then
  `I^eff(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d`;
* **`cor_quad_a_tau_only_designI_53k`**, **`cor_quad_a_tau_only_strat_53k`**: `cor:quad`(a) with `J = 0` on
  designs (I) (almost surely: distinct points of `D`) and (II) (every realisation): the limit of the quadrature
  estimator, `I^eff_n(τ) = n/2`, `I^eff_n(τ)V_τ ∼ c·n/N^d`, and maximum likelihood efficient (`thm:main1`(b)).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.StratMLR53k

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `(A⁻¹)₀₀ = (A₀₀)⁻¹` for a `1 × 1` real matrix. -/
lemma inv_fin_one_53k (A : Matrix (Fin 1) (Fin 1) ℝ) : A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_unique]
  simp [Ring.inverse_eq_inv']

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(a), `τ` the only jet coordinate, designs of any sizes** (no `ass:design`): on the model of
the `retΘ` extension built on designs `x_n` of `K_n ≥ 1` distinct points of `D`, `K_n → ∞`: `I_ττ = K_n/2`,
`ass:info`, `ass:ident` and `thm:main1`(b). -/
theorem tau_only_gen_53k (P : P1ScoreLocal' 1 N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hK1 : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) {Dset : Set E}
    {lo hi : Fin 1 → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) Dset (P1ScoreFamily.fieldO Pe K x hx Dset)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    (∀ n, Pe.Iθ K x hx n 0 0 = (K n : ℝ) / 2) ∧ InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 1 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hscale : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω := fun θ hθ ω => by
    rw [hfac θ hθ, hfac _ (box_mem hbox)]; ring
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘW : Icc lo hi ⊆ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  obtain ⟨T, -, hT⟩ := P1ScoreLocal'.coord_bound_of_compact_q hΘc P.θ0
  have hu' : ∀ ω, Pe.sc 0 ω = 1 := fun ω => P.Dℓ_ret_truth Dr hR ω hu
  have hinfo : InfoAss M := P.infoAss_unit_ret Dr hR hx hγ0 hu hK1
  have hid : IdentAss M H := P.identAss_ret Dr hR hx hu hK1 hΘW hscale (fun θ hθ => hT θ hθ 0)
    (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀ hint
  have hγd : ∀ a : Fin 1, 2 * P.γ a ≤ d := fun a => by
    rw [Subsingleton.elim a 0, hγ0, mul_zero]; exact Nat.cast_nonneg d
  have h := genmle_paper_F5 P hR (K := K) (x := x) hx (Dset := Dset) hΘc hΘcv hΘU hΘ hC2 hD hxD hK1 hKt hγd
    hinfo hid hH hHR hηs
  refine ⟨fun n => ?_, hinfo, hid, h.1⟩
  have := Pe.Iθ_self_of_unit K x hx n (a := 0) hu'
  simpa using this

/-- **The quadrature side of `cor:quad`(a) for `J = 0`**: `V_τ = κ_χ/(|D̄| eff D_{N,00})·L^d` and
`I^eff(τ) ∼ n/2` give `I^eff(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d`, `N = h^{-a}`. -/
theorem quad_tau_IV_53k {b e : Fin 1 → E → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    {n Ieff V0 : ι → ℝ} {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hI : Ieff ~[l] fun i => n i / 2) :
    (fun i => Ieff i * V0 i) ~[l]
      (fun i => (2 * π) ^ (d : ℝ) / (Dvol * eff * (volume : Measure E).real (ball 0 1)) *
        (n i / (h i ^ (-a)) ^ (d : ℝ))) := by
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
  have H := MLEJets.Quad.quad_b_tau hI (MLEJets.Quad.quad_V0 hdR hB1 hL hDvol heff hNpos hD0 hV0)
  rwa [ballConst_eq_53e hd HC.e0_pos hγ0, volReal_closedBall_eq_ball_53e hd] at H

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(a), `J = 0` (`τ` alone), design (I)**: the limit of the quadrature estimator; and for almost every
design (distinct points of `D`), `I^eff_n(τ) = n/2`, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d`, `ass:info`,
`ass:ident`, and maximum likelihood is efficient (`thm:main1`(b)), for the family `P` of `ass:L` (scale structure
`f = e^τ g`). -/
theorem cor_quad_a_tau_only_designI_53k {f χ : E → ℝ} {b e : Fin 1 → E → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : E → (E → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set E} (hDb : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0)
    (P : P1ScoreLocal' 1 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 1 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d)
    {V0 : ℕ → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ n : ℕ, V0 n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0) :
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • Z ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    (∀ n, 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 = (n : ℝ) / 2) ∧
    ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0 n) ~[atTop]
        (fun n : ℕ => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := nontrivial_freq_53e hd
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    rw [Subsingleton.elim j 0, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨quad_limit_designI_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hD hZ
    ha0 ha, ?_⟩
  filter_upwards [ae_injective_firstN_53e hd hρac, ae_mem_firstN_53e hρD] with Θ hinj hmem
  refine ⟨hinj, ?_⟩
  intro Pe x M
  obtain ⟨hI, -, hinfo, hid, hml, -⟩ := P.cor_verify_a_tau_only hR hinj hΘb hΘU hC2 hDb hmem hu hγ0P g hfac
    hH hHR hHc hHv hη₀ hint hηs
  have hIe : ∀ n, 1 / (Pe.Iθ (fun n => n) x hinj n)⁻¹ 0 0 = (n : ℝ) / 2 := fun n => by
    rw [inv_fin_one_53k, one_div, inv_inv]; exact hI n
  refine ⟨hIe, ?_, hinfo, hid, hml⟩
  have hIeq : (fun n => 1 / (Pe.Iθ (fun n => n) x hinj n)⁻¹ 0 0) ~[atTop] fun n : ℕ => (n : ℝ) / 2 :=
    IsEquivalent.refl.congr_left (Eventually.of_forall fun n => (hIe n).symm)
  exact quad_tau_IV_53k HC hd hβd hγ0 hγR hχ hχ0 hL hK ha0 (tendsto_hIid_53e hd) hvol heff hV0 hIeq

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(a), `J = 0` (`τ` alone), design (II)**: the limit of the quadrature estimator; and for every
realisation `T` of the stratified points, on the model built on the stratified designs themselves (`m ≥ m₀`):
`I^eff(τ) = n/2` (`n = #cells`), `I^eff(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d`, `ass:info`, `ass:ident`, and
maximum likelihood is efficient (`thm:main1`(b)). -/
theorem cor_quad_a_tau_only_strat_53k {f χ : E → ℝ} {b e : Fin 1 → E → ℝ} {μ : Fin 1 → ℝ} {β : ℝ}
    {γ : Fin 1 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : E → (E → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (P : P1ScoreLocal' 1 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 1 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d)
    {V0 : ℕ → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ m, V0 m = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a (h m)) 0) :
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b a (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
    ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun m =>
      stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
    let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    (∀ m, 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 = (K m : ℝ) / 2) ∧
    ((fun m => 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 * V0 (m + m₀)) ~[atTop]
        (fun m => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((K m : ℝ) / (h (m + m₀) ^ (-a)) ^ (d : ℝ)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 1 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := nontrivial_freq_53e hd
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    rw [Subsingleton.elim j 0, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨quad_limit_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hDb hsupp
    hh hhpos hZ ha0 ha, fun T hT => ?_⟩
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hn.eventually_ge_atTop 1)
  refine ⟨m₀, fun m => hm₀ _ (Nat.le_add_left _ _), ?_⟩
  intro Pe K x hx M
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hKt : Tendsto K atTop atTop := hn.comp (tendsto_add_atTop_nat m₀)
  have hK1 : ∀ m, 1 ≤ K m := fun m => hm₀ _ (Nat.le_add_left _ _)
  have hxD : ∀ m k, x m k ∈ D := fun m k =>
    stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
  obtain ⟨hI, hinfo, hid, hml⟩ := tau_only_gen_53k P hR hx hK1 hKt hΘb hΘU hC2 hDb hxD hu hγ0P g hfac hH hHR hHc
    hHv hη₀ hint hηs
  have hIe : ∀ m, 1 / (Pe.Iθ K x hx m)⁻¹ 0 0 = (K m : ℝ) / 2 := fun m => by
    rw [inv_fin_one_53k, one_div, inv_inv]; exact hI m
  refine ⟨hIe, ?_, hinfo, hid, hml⟩
  have hIeq : (fun m => 1 / (Pe.Iθ K x hx m)⁻¹ 0 0) ~[atTop] fun m => (K m : ℝ) / 2 :=
    IsEquivalent.refl.congr_left (Eventually.of_forall fun m => (hIe m).symm)
  exact quad_tau_IV_53k HC hd hβd hγ0 hγR hχ hχ0 hL hK ha0 hh' hvol heff (V0 := fun m => V0 (m + m₀))
    (fun m => hV0 _) hIeq

end MLEJets.StratMLR53k
