import Mathlib
import MLEJets.Bridge.StratDesign_53i
import MLEJets.Bridge.CorQuadStrat_53e
import MLEJets.Bridge.CorQuadMLDesignI_53i

/-!
# `cor:quad`(a) on design (II): the information side for every realization, and maximum likelihood

* `stratInj_53i`: the stratified designs are designs of distinct points;
* **`info_strat_53i`**: `thm:gdlan`(a)/`cor:verify`(a) on the stratified designs along `h → 0+`, for **every**
  realization of the points (`T j ∈ Q_j`): `Δ_{n} I(T_h) Δ_{n} → Γ`, `n = #{j : Q_j ⊆ D}`;
* `hGamma_along_53i`: the information inputs `hδI`, `hΓ`, `hδ0'`, `hδ1'` of `cor_quad_a_strat_paper_53e` from it;
* **`cor_quad_a_strat_info_53i`**: `cor:quad`(a) on design (II) with `n = #cells` (`n ∼ |D̄|h^{-d}` proved) and the
  Fisher information of the family on the stratified design, for every realization; only the estimator side
  (`hcoup` and the `lem:quadleak` (II) bounds `e2`, `η`, `δ`) is still a hypothesis;
* **`ml_efficient_strat_53i`**: maximum likelihood on design (II): for every realization and every sequence of
  cell sizes with strictly increasing `n`, the stratified designs are the designs of sizes `n_k` of a full design
  sequence satisfying `ass:design`, on which the conclusions of `cor:verify`(a) and `thm:main1`(b) hold
  (efficiency of maximum likelihood, `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expansion, minimax attainment).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.Bridge AsymptoticStats.RandomDesign GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma stratInj_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) {ι : Type*}
    {hs : ι → ℝ} (hhpos : ∀ i, 0 < hs i) {T : ι → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ i j, cube (hs i) j ⊆ D → T i j ∈ cube (hs i) j) (i : ι) :
    Function.Injective (stratDesign_53i D (hs i) (T i)) :=
  stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos i)) (hhpos i) (hT i)

set_option maxHeartbeats 2000000 in
/-- **`thm:gdlan`(a) on the stratified designs, every realization.** -/
theorem info_strat_53i {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0 : P.γ 0 = 0) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {hs : ι → ℝ} (hh : Tendsto hs l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < hs i) (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (hs i) j ⊆ D → T i j ∈ cube (hs i) j) :
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    ∀ a b : Fin (q + 1), Tendsto (fun i =>
        gdlanDelta cD (Part1Lower.gramDir σ) (stratCells_53i D (hs i)).ncard (finSuccEquiv q a) *
        designInfo_53i P (stratDesign_53i D (hs i) (T i)) (stratInj_53i hDb hhpos hT i) a b *
        gdlanDelta cD (Part1Lower.gramDir σ) (stratCells_53i D (hs i)).ncard (finSuccEquiv q b)) l
      (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b))) :=
  tendsto_info_reindex_53i P hd hDb hfr hvol hu hγ0 hγ hdiff hgrad hσm hσb hlim hA hslow
    (tendsto_n_strat_53i hd hDb hfr hvol hh).1 (stratInj_53i hDb hhpos hT)
    (fun i k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k)
    (assDesignAlong_strat_53i hd hDb hfr hvol hh T hT)

/-- The information inputs of `cor_quad_a_strat_paper_53e` from `ΔIΔ → Γ` along a filter (one boundary
coordinate, positive version of the norming). -/
theorem hGamma_along_53i {cD κ : ℝ} (hcD : 0 < cD) {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : 0 < A 0 0)
    (hκ : cD * A 0 0 / 2 = κ) {ι : Type*} {l : Filter ι} {m : ι → ℕ} (hm : Tendsto m l atTop)
    {I : ι → Matrix (Fin 2) (Fin 2) ℝ}
    (hconv : ∀ a b : Fin 2, Tendsto (fun i => gdlanDelta cD A (m i) (finSuccEquiv 1 a) * I i a b *
      gdlanDelta cD A (m i) (finSuccEquiv 1 b)) l (𝓝 (gdlanGamma A (finSuccEquiv 1 a) (finSuccEquiv 1 b)))) :
    let δ : ι → Fin 2 → ℝ := fun i a => gdlanDeltaPos cD A (m i) (finSuccEquiv 1 a)
    (∀ i a, 0 < δ i a) ∧ Tendsto (fun i => diagonal (δ i) * I i * diagonal (δ i)) l (𝓝 1) ∧
      (∀ᶠ i in l, δ i 0 ^ 2 = ((m i : ℝ) / 2)⁻¹) ∧
      (∀ᶠ i in l, δ i 1 ^ 2 = (κ * Real.log (m i))⁻¹) := by
  intro δ
  have hAd : ∀ j, 0 < A j j := fun j => by fin_cases j; exact hA
  have hev := hm.eventually (gdlanDeltaPos_eventually cD A)
  have hev1 := hm.eventually (eventually_ge_atTop 1)
  refine ⟨fun i a => gdlanDeltaPos_pos hcD hAd _ _, ?_, ?_, ?_⟩
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := hconv a b
    rw [gdlanGamma_one_53e hA a b] at h
    refine h.congr' (hev.mono fun i hi => ?_)
    simp only [δ, diagonal_mul, mul_diagonal, hi]
  · filter_upwards [hev, hev1] with i hi hi1
    have h0 : (0 : ℝ) ≤ 2 / (m i) := by positivity
    simp only [δ, hi, finSuccEquiv_zero, gdlanDelta]
    rw [Real.sq_sqrt h0, inv_div]
  · filter_upwards [hev, hev1] with i hi hi1
    have hl : 0 ≤ Real.log (m i) := Real.log_nonneg (by exact_mod_cast hi1)
    have hx : 0 ≤ cD * A 0 0 / 2 * Real.log (m i) := by positivity
    simp only [δ, hi, show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_succ, gdlanDelta]
    rw [div_pow, one_pow, Real.sq_sqrt hx, hκ, one_div]

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(a), design (II), with the Fisher information of the family on the stratified design, for every
realization** (`J = 1`, `γ₁ = d/2`, `σ₁ = ẽ₁`): the limit of the quadrature estimator `μT` (estimator side still
through `hcoup` and the `lem:quadleak` (II) bounds), and with `n = #{j : Q_j ⊆ D}` and `I_n` the information of
the family `P` on the design `(T j)_{Q_j ⊆ D}`: `I^eff_n(τ)V_τ ∼ (2π)^d/(|D̄| eff χ |B₁|)·n/N^d` and
`I^eff_n(θ₁)V₁ → 1/(a eff χ)`. -/
theorem cor_quad_a_strat_info_53i {f χ : E → ℝ} {b e : Fin 2 → E → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : E → (E → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the domain
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    -- the family (`ass:L` in `τ`, `θ₁`), `σ₁ = ẽ₁`
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily 2 N d)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0P : P.γ 0 = 0) (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hσe : ∀ y ∈ sphere (0 : E) 1, σ 0 y = e 1 y / e 0 y)
    -- the cell sizes and one realization of the stratified points
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i) (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (h i) j ⊆ D → T i j ∈ cube (h i) j)
    -- the estimator side (design space, quadrature estimator, `lem:quadcoup`/`lem:quadleak` (II))
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {μT : ι → (E → ℝ) × Ωd → EuclideanSpace ℝ (Fin 2)}
    (hmT : ∀ i, AEMeasurable (μT i) ((gaussianField (specMeasure_52s f)).prod ν))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) {δ : ι → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∃ C, ∀ᶠ i in l, δ i ≤ C * h i ^ MLEJets.Quad.sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0))
    (e2 : ι → (Fin d → ℤ) → ℝ) (he0 : ∀ i, ∀ k ∈ KNh_53b d L K₀ a (h i), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KNh_53b d L K₀ a (h i),
      e2 i k ≤ C * h i ^ (d : ℝ) * (min 1 (h i ^ 2 * ‖freqPt L k‖ ^ 2) + h i ^ 2 + δ i))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ) * (h i ^ 2 * (h i ^ (-a)) ^ 2 + h i ^ 2 + δ i))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0)
    {V0 V1 : ι → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) :
    (TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun i => 1 / (designInfo_53i P (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i))⁻¹ 0 0 * V0 i)
      ~[l] (fun i => (2 * π) ^ (d : ℝ) /
        ((volume (closure D)).toReal * eff * (volume : Measure E).real (ball 0 1)) *
        ((stratCells_53i D (h i)).ncard / (h i ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun i => 1 / (designInfo_53i P (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i))⁻¹ 1 1 *
      V1 i) l (𝓝 (1 / (a * eff))) := by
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
  obtain ⟨hn, hnh⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  have hconv := info_strat_53i P hd hDb hfr hvol hu hγ0P hγP hdiff hgrad hσm hσb hlim hA hslow hh hhpos T hT
  obtain ⟨hδI, hΓ, hδ0', hδ1'⟩ := hGamma_along_53i hcD0 hA0 hκ hn hconv
  exact cor_quad_a_strat_paper_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod ν hmT hZ ha0 ha
    hh hδ0 hδ e2 he0 he η hη0 hη hcoup hvol heff hV0 hV1 (tendsto_natCast_atTop_atTop.comp hn) hnh hδI hΓ hδ0'
    hδ1'

set_option maxHeartbeats 4000000 in
/-- **Maximum likelihood on design (II), every realization** (`cor:quad`(a), `thm:gdmle`(a)): along every sequence
of cell sizes `h_{u_k} → 0` there is a subsequence along which the stratified designs (for the given realization
`T`) are the designs of sizes `n_k` of a full design sequence `x` of distinct points of `D` satisfying `ass:design`;
on it, `ΔₙIₙΔₙ → Γ`, `ass:info`, `ass:ident` and `thm:main1`(b) hold for the family (efficiency of maximum
likelihood). -/
theorem ml_efficient_strat_53i {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (P : P1ScoreLocal' (q + 1) N d) {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {D : Set E} {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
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
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {ι : Type*} {l : Filter ι} {hs : ι → ℝ} (hh : Tendsto hs l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < hs i) (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (hs i) j ⊆ D → T i j ∈ cube (hs i) j)
    (u : ℕ → ι) (hul : Tendsto u atTop l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ∀ n, Fin n → E, ∃ hx : ∀ n, Function.Injective (x n),
    (∀ k, x (stratCells_53i D (hs (u (φ k)))).ncard = stratDesign_53i D (hs (u (φ k))) (T (u (φ k)))) ∧
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) D
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) D)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q a) *
          Pe.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hul)
  obtain ⟨x, hx, hxD, hdes, hxy⟩ := exists_full_design_53i hd hDb hfr hvol (stratInj_53i hDb hhpos hT)
    (fun i k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k)
    (assDesignAlong_strat_53i hd hDb hfr hvol hh T hT) (hul.comp hφ.tendsto_atTop) hmono
  obtain ⟨-, hconv, hinfo, hid, hml, -⟩ := P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hDb hfr hvol hxD hdes hu hγ0
    hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
  exact ⟨φ, hφ, x, hx, fun k => hxy k, hconv, hinfo, hid, hml⟩

end MLEJets.StratInfoR53i
