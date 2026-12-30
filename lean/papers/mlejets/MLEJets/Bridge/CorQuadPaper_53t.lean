import Mathlib
import MLEJets.Bridge.CorQuadBStratSplit_53t

/-!
# `cor:quad`(b), defect D7 of the third review fixed

Paper: `supp/part1.tex` l.867, Corollary `cor:quad`, setting (b); proof of `prop:quad`(c); `cor:verify`(d).

**D7.** In `cor_quad_paper_b_53s` the design-(II) conjunct put the exact order of `I^eff_n(θ_j)V_j` and `ass:info`
under the `ass:nlglobal` binders, together with `ass:ident` and maximum likelihood. The paper attaches
`ass:nlglobal` only to the last two (`prop:quad`(c): "`I^eff_n(θ_j)V_j ≥ c(n/N^d)^{1-2γ_j/d}`, and the maximum
likelihood estimator attains `I^eff_n` under Assumption `ass:nlglobal`"; `cor:verify`(d): "`ass:info` holds [under
`ass:ellip`, `ass:scorebounds`, `ass:nlnondeg`], and `ass:ident` holds under … `ass:nlglobal`"). Here:

* **`cor_quad_b_strat_pre_53t`** (paper form, preamble of (b) only): for every realisation of the stratified
  design, with the canonical shift `m₀ = stratM0_53t D h` (every design has a cell from `m₀` on), lower and upper
  bounds `c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, and `InfoAss`, with the
  paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` under the Theorem-3 hypotheses;
* **`cor_quad_b_strat_ml_53t`**: with `C²`, `ass:nlglobal` and the `H` data in addition, `IdentAss` and maximum
  likelihood for the **same** model (same `m₀`);
* **`cor_quad_paper_b_53t`**: the (b) bundle. Same hypotheses and the same other clauses as
  `cor_quad_paper_b_53s` (taken from it); the design-(II) clause is replaced by an **unguarded** conjunct
  (`#cells ≥ 1` from `m₀` on; exact order and `InfoAss`, every realisation) and a conjunct with the `ass:nlglobal`
  premises that gives only `IdentAss ∧ ML`, for the same model.
* **`cor_quad_paper_b_linked_53t`**: the bundle for a family tied to the field, `exp ℓ(θ₀,η₀) = f` (review 53s,
  minor point 1; the bundle is universal in the family, so this is a specialisation that makes the link visible).

Band rounding: the frequency set of the estimator is `K₀ ≤ |2πm/L| ≤ ⌊h^{-a}⌋ - 1` (`cutoff_53b`), i.e. the paper's
`K₀ ≤ |k| ≤ N` with `N` rounded down; the rounding is asymptotically immaterial (`(⌊N⌋-1)/N → 1`), and every
constant and rate is stated against the unrounded `N = h^{-a}`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.CorQuadR53t

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i MLEJets.StratMLR53k MLEJets.CorQuadR53q MLEJets.NRateR53s
open MLEJets.CorQuadR53s

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(b), design (II), preamble of (b) only, paper form** (D7): the Theorem-3 hypotheses on the field
(`AssC`, known smoothness), a taper `χ ≢ 0`, `D` bounded with `|∂D| = 0`, `|D̄| > 0`, `h → 0⁺`, the paper's
`V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` (`N = h^{-a}`, `a > 0`) for a coordinate of order `γ_j < d/2`; the family
(`ass:ellip`, `ass:scorebounds`, `|∇ log f| ≤ C/(1+|ω|)` at the truth, `ass:nlnondeg`) with `γ_b = γ_j`. Then from
the canonical shift `m₀ = stratM0_53t D h` every design has a cell, and for every realisation `T`:
`c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, and `ass:info`. No `ass:nlglobal`. -/
theorem cor_quad_b_strat_pre_53t {q : ℕ} (P : P1ScoreLocal' q N d)
    {J : ℕ} {χ : E → ℝ} {bq eq : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}
    (HC : Microergodic.AssC bq eq β γ γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {aN : ℝ} (ha0 : 0 < aN) (j : Fin (J + 1)) (hj : γ j < d / 2) {V : ℕ → ℝ}
    (hV : ∀ m, V m = kappaChi_53b L χ * ((GcContBd_52y eq γ)⁻¹) j j / contD_53b bq χ L K₀ (cutoff_53b aN (h m)) j)
    (b : Fin q) (hγb : P.γ b = γ j) :
    (∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard) ∧
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
      let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun _ =>
        stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
      let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      (∃ c > (0 : ℝ), ∀ᶠ m in atTop,
        c * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤ 1 / (M.I m)⁻¹ b b * V (m + m₀)) ∧
      (∃ C : ℝ, ∀ᶠ m in atTop,
        1 / (M.I m)⁻¹ b b * V (m + m₀) ≤ C * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
      InfoAss M := by
  have := nontrivial_freq_53e hd
  have hspec := stratM0_spec_53t hd hDb hfr hvol hh
  refine ⟨hspec, fun T hT => ?_⟩
  have hVeq := V_clause_interior_paper_53t HC hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK hfr hvol ha0 hh j hj hV
  have hKV := V_const_pos_53t (χ := χ) HC hd hβd hγ0 hmono hγle hγR hχ hχ0 hfr hvol j hj
  exact cor_quad_b_strat_pre_gen_53t P hR hΘc hΘcv hΘU hΘ hd hDb hfr hvol hh hhpos T hT hγd hdiff hgrad hfd hlog
    hbl hgr hj hKV hVeq b hγb (stratM0_53t D h) hspec

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), design (II), the `ass:nlglobal` part** (D7), for the same model as
`cor_quad_b_strat_pre_53t` (canonical `m₀ = stratM0_53t D h`): under `C²`, `ass:nlglobal` and the `H` data of
`ass:ident` in addition, `IdentAss` and the efficiency of maximum likelihood, every realisation. -/
theorem cor_quad_b_strat_ml_53t {q : ℕ} (P : P1ScoreLocal' q N d) (hd : 0 < d)
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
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
    (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j) :
    let m₀ := stratM0_53t D h
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun _ =>
      stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
    let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := nontrivial_freq_53e hd
  exact cor_quad_b_strat_ml_gen_53t P hR hΘc hΘcv hΘU hΘ hd hC2 hDb hfr hvol hh hhpos T hT hγd hdiff hgrad hbl hgr
    Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs (stratM0_53t D h)
    (stratM0_spec_53t hd hDb hfr hvol hh)

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`, setting (b)** (a coordinate `θ_b` of order `γ_j < d/2`, any jet, no nuisance coordinates), designs
(I) and (II), for any continuous modification `Y'`, with the paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` and `eff(χ)`.
All clauses of `cor_quad_paper_b_53s` except its design-(II) clause hold under the preamble of (b) (no
`ass:nlglobal`). D7: on design (II), **also under the preamble of (b) only**, from the canonical shift
`m₀ = stratM0_53t D h` every design has a cell, and for every realisation `c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤
C(n/N^d)^{1-2γ_j/d}` eventually and `ass:info` hold. **Under the conditions of `cor:verify`(d) in addition**
(`ass:nlglobal`, premises of that conjunct only): `ass:ident` and maximum likelihood attains `I^eff`, for the same
model. -/
theorem cor_quad_paper_b_53t {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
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
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- any continuous modification `Y'` of the field (M6: `∀` continuous modification, not `∃`)
    (Y' : E → (E → ℝ) → ℝ) (hYc : ∀ ω, Continuous fun t => Y' t ω) (hYm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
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
    -- `ass:nlnondeg` (part of the preamble of (b))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the coordinate, the band exponents and the paper's variance `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    (j : Fin (J + 1)) (hj : γ j < d / 2) (bI : Fin q) (hγb : P.γ bI = γ j)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, 0 < ((GcContBd_52y e γ)⁻¹) j j) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    -- `n/N^d ≍ n^{1-a}`: exactly `n^{1-a}` on design (I), `∼ |D̄|^a n^{1-a}` on design (II)
    (∀ n : ℕ, 0 < n → (n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ) = (n : ℝ) ^ (1 - aI)) ∧
    ((fun m => ((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ~[atTop]
      fun m => (volume (closure D)).toReal ^ aII * ((stratCells_53i D (h m)).ncard : ℝ) ^ (1 - aII)) ∧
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
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the variance `V_j ∼ K_j N^{-(d-2γ_j)}`, both designs
    (VI ~[atTop] fun n : ℕ => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) *
        (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    (VII ~[atTop] fun m => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) * (h m ^ (-aII)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    -- `(I_n)_{bb} ≤ C n^{1-2γ_j/d}` for every design
    (∃ C, ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)), (∀ n k, x n k ∈ D) →
      ∀ n, 1 ≤ K n → Pe.Iθ K x hx n bI bI ≤ C * (K n : ℝ) ^ (1 - 2 * Pe.γ bI / d)) ∧
    -- `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`, design (I), every realisation of distinct points of `D`
    (∃ C, ∀ᶠ n : ℕ in atTop, ∀ Θ' : ℕ → E, ∀ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      (∀ n k, firstN_53e n Θ' k ∈ D) → Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- the same, design (II), every realisation
    (∃ C, ∀ᶠ m in atTop, ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
        designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m) bI bI * VII m ≤
          C * (((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- design (II), preamble of (b) only (review 53s, D7; `prop:quad`(c), `cor:verify`(d) first sentence): from
    -- the canonical shift `m₀ = stratM0_53t D h` on every design has a cell, and for every realisation the exact
    -- order of `I^eff_n(θ_b)V_j` and `ass:info` hold; no `ass:nlglobal`
    (∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard) ∧
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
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
      InfoAss M) ∧
    -- design (II), under the conditions of `cor:verify`(d) in addition (`ass:nlglobal`: premises of this clause
    -- only): `ass:ident` and maximum likelihood attains `I^eff`, for the same model (same `m₀`), every realisation
    (∀ (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω) →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω) →
      ∀ (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ)),
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω) →
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω)) →
      (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
        c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
          ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2) →
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun _ =>
        stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
      let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- design (I), almost surely: `(I_n)_{bb}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`
    (∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      Tendsto (fun n : ℕ => Real.log (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n) /
        Real.log n) atTop (𝓝 ((1 - aI) * (1 - 2 * γ j / d)))) := by
  intro S eff Pe
  have := nontrivial_freq_53e hd
  have hd1 : 1 ≤ d := hd
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, -, c17⟩ :=
    cor_quad_paper_b_53s HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρD hc hlow
      hh hhpos Y' hYc hYm hmod P hR hΘc hΘcv hΘU hΘ hC2 hγd hdiff hgrad hfd hlog hbl hgr hH hHR hHc hHv hη₀ hint hηs
      j hj bI hγb haI0 haI haII0 haII hVI hVII
  have hpre := cor_quad_b_strat_pre_53t P HC hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK hR hΘc hΘcv hΘU hΘ hDb hfr
    hvol hh hhpos hγd hdiff hgrad hfd hlog hbl hgr haII0 j hj hVII bI hγb
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hpre.1, hpre.2,
    fun Lω AL hAL hLd hLb Sω hSd hSb hglob T hT => cor_quad_b_strat_ml_53t P hd hR hΘc hΘcv hΘU hΘ hC2 hDb hfr
      hvol hh hhpos hγd hdiff hgrad hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs T hT, c17⟩

set_option maxHeartbeats 16000000 in
/-- **`cor:quad`(b), linked form** (review 53s, minor point 1): `cor_quad_paper_b_53t` for a family whose truth is
the field's spectral density, `exp ℓ(θ₀,η₀) = f`; the smoothness and log-gradient conditions are then stated on `f`
itself. Same conclusions. -/
theorem cor_quad_paper_b_linked_53t {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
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
    (hρD : ρ Dᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- any continuous modification `Y'` of the field (M6: `∀` continuous modification, not `∃`)
    (Y' : E → (E → ℝ) → ℝ) (hYc : ∀ ω, Continuous fun t => Y' t ω) (hYm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- the family: `ass:ellip`, `ass:scorebounds` (`P : P1ScoreLocal'`, `C²`), no nuisance
    {q : ℕ} (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
    (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ a, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1))
    (hgrad : ∃ Cg : ℝ, ∀ a (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ a + 1) ω)
    -- `|∇_ω log f| ≤ Cw₁`
    -- the family is tied to the field: `exp ℓ(θ₀, η₀) = f` (the density of the field is the truth of the family)
    (hlink : ∀ ω, Real.exp (P.ℓ P.θ0 P.η0 ω) = f ω)
    (hfd : Differentiable ℝ f) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (f ξ)) ω (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    -- `ass:nlnondeg` (part of the preamble of (b))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ a,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ a, v a ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ a, v a * P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    -- the coordinate, the band exponents and the paper's variance `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`
    (j : Fin (J + 1)) (hj : γ j < d / 2) (bI : Fin q) (hγb : P.γ bI = γ j)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) {VI VII : ℕ → ℝ}
    (hVI : ∀ n : ℕ, VI n = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    (hVII : ∀ m, VII m = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    -- D1: `eff(χ) > 0`, `κ_χ = L^d/(|D̄| eff(χ))`, `(G⁻¹)_{jj} > 0`
    (0 < eff ∧ kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * eff) ∧
      ∀ j, 0 < ((GcContBd_52y e γ)⁻¹) j j) ∧
    -- design (II): `n = #cells ∼ |D̄| h^{-d}`
    Tendsto (fun m => h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / (volume (closure D)).toReal))
      atTop (𝓝 1) ∧
    -- `n/N^d ≍ n^{1-a}`: exactly `n^{1-a}` on design (I), `∼ |D̄|^a n^{1-a}` on design (II)
    (∀ n : ℕ, 0 < n → (n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ) = (n : ℝ) ^ (1 - aI)) ∧
    ((fun m => ((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ~[atTop]
      fun m => (volume (closure D)).toReal ^ aII * ((stratCells_53i D (h m)).ncard : ℝ) ^ (1 - aII)) ∧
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
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the variance `V_j ∼ K_j N^{-(d-2γ_j)}`, both designs
    (VI ~[atTop] fun n : ℕ => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) *
        (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    (VII ~[atTop] fun m => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) * (h m ^ (-aII)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    -- `(I_n)_{bb} ≤ C n^{1-2γ_j/d}` for every design
    (∃ C, ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)), (∀ n k, x n k ∈ D) →
      ∀ n, 1 ≤ K n → Pe.Iθ K x hx n bI bI ≤ C * (K n : ℝ) ^ (1 - 2 * Pe.γ bI / d)) ∧
    -- `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`, design (I), every realisation of distinct points of `D`
    (∃ C, ∀ᶠ n : ℕ in atTop, ∀ Θ' : ℕ → E, ∀ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      (∀ n k, firstN_53e n Θ' k ∈ D) → Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- the same, design (II), every realisation
    (∃ C, ∀ᶠ m in atTop, ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
        designInfo_53i Pe (stratDesign_53i D (h m) (T m)) (stratInj_53i hDb hhpos hT m) bI bI * VII m ≤
          C * (((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-aII)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    -- design (II), preamble of (b) only (review 53s, D7; `prop:quad`(c), `cor:verify`(d) first sentence): from
    -- the canonical shift `m₀ = stratM0_53t D h` on every design has a cell, and for every realisation the exact
    -- order of `I^eff_n(θ_b)V_j` and `ass:info` hold; no `ass:nlglobal`
    (∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard) ∧
    (∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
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
      InfoAss M) ∧
    -- design (II), under the conditions of `cor:verify`(d) in addition (`ass:nlglobal`: premises of this clause
    -- only): `ass:ident` and maximum likelihood attains `I^eff`, for the same model (same `m₀`), every realisation
    (∀ (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω) →
      (∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω) →
      ∀ (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ)),
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω) →
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
        ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω)) →
      (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
        c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
          ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2) →
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun _ =>
        stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
      let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η)) ∧
    -- design (I), almost surely: `(I_n)_{bb}V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`
    (∀ᵐ Θ' ∂(Measure.infinitePi fun _ : ℕ => ρ), ∃ hx : ∀ n, Function.Injective (firstN_53e n Θ'),
      Tendsto (fun n : ℕ => Real.log (Pe.Iθ (fun n => n) (fun n => firstN_53e n Θ') hx n bI bI * VI n) /
        Real.log n) atTop (𝓝 ((1 - aI) * (1 - 2 * γ j / d))))  := by
  have hfd' : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    have e : (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) = f := funext hlink
    rw [e]; exact hfd
  have hlog' : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖) := fun ω k => by
    simp only [hlink]; exact hlog ω k
  exact cor_quad_paper_b_53t HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hDb hfr hvol hsupp hD hρD hc
    hlow hh hhpos Y' hYc hYm hmod P hR hΘc hΘcv hΘU hΘ hC2 hγd hdiff hgrad hfd' hlog' hbl hgr hH hHR hHc hHv hη₀ hint
    hηs j hj bI hγb haI0 haI haII0 haII hVI hVII

end MLEJets.CorQuadR53t
