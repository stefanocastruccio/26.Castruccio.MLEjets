import Mathlib
import MLEJets.Bridge.CorQuadDesignIAe_53e
import MLEJets.Bridge.P1CorVerifyAPaper

/-!
# `cor:quad`(a), design (I): "maximum likelihood is efficient (almost surely)"

Paper: `supp/part1.tex`, Corollary `cor:quad`(a): "... then maximum likelihood is efficient on both designs (almost
surely on design (I))", proof via `thm:gdmle`(a) = `cor:verify`(a) + `thm:main1`(b).

* **`ml_efficient_designI_ae_53i`**: for the paper's family in the coordinates `τ`, `θ₁, …, θ_q` (`ass:L`, the
  hypotheses of the library's `cor_verify_a_paper`), on the random design (I) `T_n = {t₁, …, t_n}`, `t_i` i.i.d.
  `ρ ≥ c·vol|_D`, `ρ(Dᶜ) = 0`, `ρ ≪ vol`: for almost every design sequence, `ΔₙIₙΔₙ → Γ`, `ass:info`, `ass:ident`
  and both clauses of `thm:main1`(b) (every maximiser selection, nuisance fixed or maximised, satisfies
  `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands and attains the minimax bound), plus the convergence of `η̂`.
* **`cor_quad_a_designI_ml_53i`**: `cor:quad`(a) on design (I) in full, for one family: the limit of the quadrature
  estimator (unconditional), and almost surely in the design: `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d`,
  `I^eff_n(θ₁)V₁ → 1/(a eff χ)` with `I_n` the information of the (extended) family `Pe` on `T_n`, and maximum
  likelihood for the same `Pe` on the same `T_n` is efficient (`thm:main1`(b)).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadMLR53i

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.Bridge GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **Maximum likelihood is efficient on design (I), almost surely** (`cor:quad`(a), `thm:gdmle`(a)). -/
theorem ml_efficient_designI_ae_53i {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (P : P1ScoreLocal' (q + 1) N d) {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {D : Set E} {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ),
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let x : ∀ n, Fin n → E := fun n => firstN_53e n Θ
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
    (∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q a) *
          Pe.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] AsymptoticStats.fieldLogLik Pe.μ0 D (Pe.Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q + 1) Pe.μ0 (fun n => x (n + 1)) Lc H S) := by
  have := nontrivial_freq_53e hd
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd hDb hc hlow))
  filter_upwards [hgood] with Θ hΘ
  exact ⟨hΘ.1, P.cor_verify_a_paper hR hd hΘ.1 hbox hΘU hC2 hDb hfr hvol hΘ.2.1 hΘ.2.2 hu hγ0 hγ hdiff hgrad
    hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(a), design (I), with maximum likelihood** (`J = 1`, `γ₁ = d/2`; one family `P` in the coordinates
`τ`, `θ₁` with `σ₁ = ẽ₁`): the limit of the quadrature estimator; and for almost every design sequence, the two
information–variance products of `cor:quad`(a) with `I_n` the information of the extended family `Pe` on
`T_n = {t₁, …, t_n}`, and the efficiency of maximum likelihood for `Pe` on the same designs (`thm:main1`(b)). -/
theorem cor_quad_a_designI_ml_53i {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : E → (E → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the domain and the design (I)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    (hρac : ρ ≪ volume) (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    -- the parametric family (`ass:L` in the coordinates `τ`, `θ₁`), with `σ₁ = ẽ₁`
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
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
    -- the limit law and the variances
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d)
    {V0 V1 : ℕ → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ n : ℕ, V0 n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1 : ∀ n : ℕ, V1 n = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 1) :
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
    ((fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 0 0 * V0 n) ~[atTop]
        (fun n : ℕ => (2 * π) ^ (d : ℝ) /
          ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
          ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ))) ∧
      Tendsto (fun n => 1 / (Pe.Iθ (fun n => n) x hx n)⁻¹ 1 1 * V1 n) atTop (𝓝 (1 / (a * eff)))) ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set Dvol := (volume (closure D)).toReal
  set cD := 2 * (Dvol / (2 * d * (2 * π) ^ d)) with hcD
  have hcD0 : 0 < cD := by positivity
  set A := Part1Lower.gramDir σ
  have hA0 : 0 < A 0 0 := hA.diag_pos
  have hAe : A 0 0 = sphNormSq_53e e 1 := by
    simp only [A, Part1Lower.gramDir, Matrix.of_apply, sphNormSq_53e]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hσe y.1 y.2, sq]
  have hκ : cD * A 0 0 / 2 = Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) := by
    rw [hAe, rpow_natCast, hcD]; ring
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd hDb hc hlow))
  obtain ⟨Θ₀, hΘ₀⟩ := hgood.exists
  refine ⟨?_, ?_⟩
  · have hP := P.cor_verify_a_paper hR hd hΘ₀.1 hΘb hΘU hC2 hDb hfr hvol hΘ₀.2.1 hΘ₀.2.2 hu hγ0P hγP hdiff hgrad
      hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
    obtain ⟨-, hconv, -, -, -, -⟩ := hP
    obtain ⟨hδ, hΓ, hδ0, hδ1⟩ := hGamma_of_conv_53e hcD0 hA0 hκ hconv
    exact (cor_quad_a_designI_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hD hZ ha0 ha
      hvol heff hV0 hV1 hδ hΓ hδ0 hδ1).1
  · filter_upwards [hgood] with Θ hΘ
    refine ⟨hΘ.1, ?_⟩
    have hP := P.cor_verify_a_paper hR hd hΘ.1 hΘb hΘU hC2 hDb hfr hvol hΘ.2.1 hΘ.2.2 hu hγ0P hγP hdiff hgrad
      hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
    obtain ⟨-, hconv, -, -, hml, -⟩ := hP
    obtain ⟨hδ, hΓ, hδ0, hδ1⟩ := hGamma_of_conv_53e hcD0 hA0 hκ hconv
    exact ⟨(cor_quad_a_designI_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod hD hZ ha0 ha
      hvol heff hV0 hV1 hδ hΓ hδ0 hδ1).2, hml⟩

end MLEJets.QuadMLR53i
