import MLEJets.Bridge.GdperWhittle_56b
import MLEJets.Bridge.GdperiodicInfoLan_53y
import MLEJets.Bridge.GdperiodicMle_53y
import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.P3ProfGridL2

/-!
# `thm:gdperiodic` (periodic designs), the whole theorem

Paper: `supp/part1.tex` l.443-448. `Pat : PerPattern d p` the periodic pattern, `PerDesign_56b` the design
`T_h = {h(x_r+λ)} ∩ D` along `h = hₙ → 0` (all pattern points in `D°` are observed), `Ĩ^per = Pat.Iper |D̄| h f ∂f`,
`Δ_h = diag(Ĩ^per_h)^{-1/2}`. Clause map of **`P1ScoreLocal'.thm_gdperiodic_paper_56b`**:
* (1) from Assumptions A-B at the truth and C for `Ĩ^per` only: `Δ_h(I_h - Ĩ^per_h)Δ_h → 0`; LAN with limit `Γ^per`
  in the norming `Δ_h` (expansion for bounded `uₙ`, `Z_h ⇒ N(0,Γ^per)`), the model point `ρₙ⊙u` being `ϑ₀ + Δ_hu`;
* (2) adding (B2) on `Θ` and the analogue of Assumption D (`BnPerL`): the conclusion of `thm:mle`: every measurable
  maximiser of the likelihood over `Θ` has `Δ_h⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ^{per,-1})` (with the expansion), and so has the REML
  estimator based on contrasts spanning the orthogonal complement of `r₀` linearly independent regressors, under every
  mean `Xξ`;
* (3) adding `ass:H`(i) (fields of `P` on `U × H'`) and `ass:H`(ii) for `Ĩ^per` ((B2) at every `(ϑ₀,η)`, `η ∈ H`):
  `thm:nuislan` (a) both displays (`Δ_h{Ĩ^per_h(η) - Ĩ^per_h(η₀)}Δ_h → 0`, `Δ_h{I_h(η) - Ĩ^per_h(η₀)}Δ_h → 0`), (b), (c)
  (`NuisLan_56b`) and `thm:indep` (a), (b), (c) (`Indep_56b`), all with `Γ^per`.

`Θ`, `R` name the model in (1), (3) (any compact convex neighbourhood of `ϑ₀` in `U`; `H ⊆ B(η₀,R)`). In (2) there is
no nuisance: it is held at `η₀`. `D ⊆ closure(D°)` is used for `thm:indep` only.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Periodic

open Filter Topology Matrix Metric GaussianLean

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Density of a full periodic design** in `D ⊆ closure(D°)` as `h → 0`. -/
theorem periodic_dense_56b (Pat : PerPattern d p) {Dd : Set E} (hDint : Dd ⊆ closure (interior Dd))
    {K : ℕ → ℕ} (hK1 : ∀ n, 1 ≤ K n) {x : ∀ n, Fin (K n) → E} (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p) (lam : ∀ n, Fin (K n) → Fin d → ℤ)
    (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l) :
    ∀ y ∈ Dd, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ j, dist (x n j) y < ε := by
  intro y hy ε hε
  obtain ⟨y', hy'i, hyy'⟩ := Metric.mem_closure_iff.1 (hDint hy) (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y' hy'i
  have r0 : Fin p := r 0 ⟨0, hK1 0⟩
  set L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' Pat.B) with hL
  set e : (Fin d → ℝ) →L[ℝ] E :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) ≃L[ℝ] E).toContinuousLinearMap with he
  have he_apply : ∀ z : Fin d → ℝ, e z = WithLp.toLp 2 z := fun z => rfl
  have hL_apply : ∀ z, L z = Pat.B *ᵥ z := fun z => rfl
  set Cb : ℝ := ‖e‖ * ‖L‖ with hCbdef
  have hCb : 0 ≤ Cb := by positivity
  have hmin : 0 < min ρ (ε / 2) := lt_min hρ (half_pos hε)
  have hev : ∀ᶠ n in atTop, h n * Cb < min ρ (ε / 2) := by
    have : Tendsto (fun n => h n * Cb) atTop (𝓝 0) := by simpa using hh0.mul_const Cb
    exact this.eventually (gt_mem_nhds hmin)
  filter_upwards [hev] with n hn'
  set v : Fin d → ℝ := Pat.B⁻¹ *ᵥ ((h n)⁻¹ • WithLp.ofLp y' - Pat.x r0) with hv
  set ls : Fin d → ℤ := fun i => ⌊v i⌋ with hls
  have hBv : Pat.B *ᵥ v = (h n)⁻¹ • WithLp.ofLp y' - Pat.x r0 := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 Pat.B_det), one_mulVec]
  set w : Fin d → ℝ := intVec ls - v with hw
  have hfr : ‖w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [hw, Pi.sub_apply, intVec, hls, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (v i)]
    · linarith [Int.floor_le (v i)]
  have hkey : Pat.tpt (h n) r0 ls = WithLp.ofLp y' + h n • (Pat.B *ᵥ w) := by
    have hB : Pat.B *ᵥ intVec ls = Pat.B *ᵥ v + Pat.B *ᵥ w := by
      rw [← Matrix.mulVec_add, hw]; congr 1; abel
    unfold PerPattern.tpt
    rw [hB, hBv, smul_add, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ (hh n).ne', one_smul]
    abel
  have hy' : (y' : E) = WithLp.toLp 2 (WithLp.ofLp y') := rfl
  have hdiff : (WithLp.toLp 2 (Pat.tpt (h n) r0 ls) : E) - y' = e (h n • L w) := by
    rw [he_apply, hL_apply, hkey, hy', ← WithLp.toLp_sub]
    congr 1; abel
  have hdist : dist (WithLp.toLp 2 (Pat.tpt (h n) r0 ls) : E) y' < min ρ (ε / 2) := by
    rw [dist_eq_norm, hdiff]
    calc ‖e (h n • L w)‖ ≤ ‖e‖ * ‖h n • L w‖ := e.le_opNorm _
      _ ≤ ‖e‖ * (h n * (‖L‖ * 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hh n)]
          refine mul_le_mul_of_nonneg_left ((L.le_opNorm w).trans ?_) (hh n).le
          exact mul_le_mul_of_nonneg_left hfr (norm_nonneg _)
      _ = h n * Cb := by rw [hCbdef]; ring
      _ < min ρ (ε / 2) := hn'
  have hmem : (WithLp.toLp 2 (Pat.tpt (h n) r0 ls) : E) ∈ interior Dd :=
    hball (Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _)))
  obtain ⟨j, hr, hl⟩ := hfull n r0 ls hmem
  refine ⟨j, ?_⟩
  rw [hxe, hr, hl]
  calc dist (WithLp.toLp 2 (Pat.tpt (h n) r0 ls) : E) y
      ≤ dist (WithLp.toLp 2 (Pat.tpt (h n) r0 ls) : E) y' + dist y' y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdist.trans_le (min_le_right _ _)) (by rw [dist_comm]; exact hyy')
    _ = ε := by ring

/-- **The periodic design `T_h = {h(x_r + λ) : r ≤ p, λ ∈ Λ} ∩ D`**, `h = hₙ → 0`, `hₙ ∈ (0,1]`: `D` bounded with nonempty
interior and `|∂D| = 0`; the points `x n j`, `j < Kₙ`, are distinct points of `D` of the form `hₙ(x_r + Bk)`, and every
such point in `D°` is one of them. `x_1, …, x_p` are distinct modulo `Λ`. -/
structure PerDesign_56b (Pat : PerPattern d p) (Dd : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (h : ℕ → ℝ) :
    Prop where
  distinct : Pat.Distinct
  bdd : Bornology.IsBounded Dd
  frontier_null : MeasureTheory.volume (frontier Dd) = 0
  interior_ne : (interior Dd).Nonempty
  inj : ∀ n, Function.Injective (x n)
  one_le : ∀ n, 1 ≤ K n
  h_pos : ∀ n, 0 < h n
  h_le : ∀ n, h n ≤ 1
  h_zero : Tendsto h atTop (𝓝 0)
  mem : ∀ n j, x n j ∈ Dd
  rep : ∃ (r : ∀ n, Fin (K n) → Fin p) (lam : ∀ n, Fin (K n) → Fin d → ℤ),
    (∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j))) ∧
    ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreLocal'

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic ProbabilityTheory MLEJets.Shared56b MLEJets.MeanE

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `f_{ϑ₀,η}` in coordinates `ℝ^d`. -/
def fηL_56b (P : P1ScoreLocal' q N d) (η : N) (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ P.θ0 η (WithLp.toLp 2 v))

/-- `∂_af_{ϑ₀,η}` in coordinates `ℝ^d`. -/
def gηL_56b (P : P1ScoreLocal' q N d) (η : N) (a : Fin q) (v : Fin d → ℝ) : ℝ :=
  P.Dℓ P.θ0 η (WithLp.toLp 2 v) (Pi.single a 1) * P.fηL_56b η v

/-- **(B2) of Assumption B at `(ϑ₀,η)`** with constant `CB`: `f = f_{ϑ₀,η}` and `∂_af` are differentiable in `ω` with
`|∇f| ≤ CB(1+|ω|)⁻¹f` and `|∇∂_af| ≤ CB w_{γ_a}(1+|ω|)⁻¹f`. -/
def B2At_56b (P : P1ScoreLocal' q N d) (η : N) (CB : ℝ) : Prop :=
  0 ≤ CB ∧ (∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 η y)) x) ∧
  (∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 η y)) x‖ ≤ CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 η x)) ∧
  (∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.Dℓ P.θ0 η y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η y)) x) ∧
  ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.Dℓ P.θ0 η y (Pi.single a 1) * Real.exp (P.ℓ P.θ0 η y)) x‖ ≤
    CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 η x)

set_option maxHeartbeats 4000000 in
/-- **`thm:gdperiodic`**; clause map and hypotheses in the module docstring. -/
theorem thm_gdperiodic_paper_56b (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {R : ℝ} (hR : 0 < R)
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hd : 0 < d) (hγd : ∀ a, 2 * P.γ a ≤ d) (Pat : PerPattern d p) {Dd : Set E} {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} {h : ℕ → ℝ} (hdes : PerDesign_56b Pat Dd K x h)
    -- Assumption C for `Ĩ^per`, with limit `Γ^per`
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    -- (B2) at the truth
    {CB : ℝ} (hB2 : P.B2At_56b P.η0 CB) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe K x hdes.inj Θ Dd (P1ScoreFamily.fieldO Pe K x hdes.inj Dd)
      (P1ScoreFamily.trG Pe K x hdes.inj) (P1ScoreFamily.klG Pe K x hdes.inj) (P1ScoreFamily.klM' Pe K x hdes.inj)
    let Ip : ℕ → N → Fin q → Fin q → ℝ := fun n η a b =>
      Pat.Iper (volume (closure Dd)).toReal (h n) (P.fηL_56b η) (P.gηL_56b η) a b
    let Δh : ℕ → Fin q → ℝ := fun n a => Ip n P.η0 a a ^ (-(1 : ℝ) / 2)
    let ρ : ℕ → Fin q → ℝ := fun n a => Δh n a / M.Δ n a
    let Iη : ℕ → N → Matrix (Fin q) (Fin q) ℝ := fun n η => Pe.IθAt_56b K x hdes.inj n η
    -- (1) information and LAN
    ((∀ a b, Tendsto (fun n => Δh n a * (Iη n P.η0 a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, ∀ u : Fin q → ℝ, p3Loc P.θ0 (M.Δ n) (fun a => ρ n a * u a) = P.θ0 + fun a => Δh n a * u a) ∧
      (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
        ConvP (Pb M.E M.E.η₀) (fun n ω => (M.E.L n (fun a => ρ n a * u n a) M.E.η₀ ω - M.E.L n 0 M.E.η₀ ω) -
          (u n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) - quad Γ (u n) / 2))) ∧
      ∀ (_hP : ∀ n u, IsProbabilityMeasure (M.E.P n u M.E.η₀)),
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * M.E.Z n M.E.η₀ ω a)) atTop id
          (fun n => M.E.P n 0 M.E.η₀) (multivariateGaussian 0 Γ)) ∧
    -- (2) maximum likelihood and REML
    (P.ScoreC2 →
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
        c * ‖fun a => (θ a - P.θ0 a) / Δh n a‖ ^ 2 - C ≤ P.BnPerL Pat (h n) θ) →
      ∀ (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) (AL : ℝ), 0 ≤ AL →
      (∀ θ ∈ Θ, ∀ ω : E, HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω) → (∀ θ ∈ Θ, ∀ ω : E, ‖Lω θ ω‖ ≤ AL * (1 + ‖ω‖)⁻¹) →
      ∀ (Gω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ)),
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E,
        HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 ω')) (Gω θ a ω) ω) →
      (∀ θ ∈ Θ, ∀ a, ∀ ω : E,
        ‖Gω θ a ω‖ ≤ AL * wN (P.γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp (P.ℓ θ P.η0 ω)) →
      letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
        (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
      -- maximum likelihood
      (∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ {P.η0} S → (∀ n, Measurable fun ω => (S n ω).1) →
        AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
          ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a) -
            Γ⁻¹ *ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a)‖) ∧
        TendstoInDistribution
          (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a))
          atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- REML
      ∀ (r₀ : ℕ) (k : ℕ → ℕ) (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
        (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
        (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n),
        let DM : MeanData K q N r₀ := meanDataOfSpan (m := K) ((Pe.cov K x M.Δ).toCovData hdes.inj (fun _ _ _ _ => Real.exp_pos _) (Pe.DrE M.Δ))
          Xr hXr Ac hspan hk
        ∀ (ξ : Fin r₀ → ℝ) (S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N),
          MaxSel DM.meanExt.LA (fun n => DM.meanExt.Pξ n ξ) M.Uθ {P.η0} S → (∀ n, Measurable fun ω => (S n ω).1) →
          letI : ∀ n, IsProbabilityMeasure (DM.Pξ n ξ) := fun n => MeanData.isProbabilityMeasure_Pξ DM n ξ
          TendstoInDistribution
            (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a))
            atTop id (fun n => DM.Pξ n ξ) (multivariateGaussian 0 Γ⁻¹)) ∧
    -- (3) nuisance: `thm:nuislan` and `thm:indep`
    ∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ ball P.η0 R → (∀ η ∈ H, P.B2At_56b η CB) →
      (∀ η ∈ H, ∀ a b, Tendsto (fun n => Δh n a * (Ip n η a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0) ∧
        Tendsto (fun n => Δh n a * (Iη n η a b - Ip n P.η0 a b) * Δh n b) atTop (𝓝 0)) ∧
      NuisLan_56b M.E ρ Γ H ∧
      (Dd ⊆ closure (interior Dd) → Indep_56b Pe.μ0 M.E x Dd Pe.Qf ρ Γ H) := by
  intro Pe M Ip Δh ρ Iη
  obtain ⟨hDi, hDb, hfr, hDint, hx, hK1, hh, hh1, hh0, hxD, r, lam, hxe, hfull⟩ := id hdes
  obtain ⟨hCB, hdf, hbf, hdg, hbg⟩ := hB2
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hf0 : Pe.f0R = P.f0L := P.ret_f0R Dr hR
  have hg0 : Pe.g0R = P.g0L := P.ret_g0R Dr hR
  have hℓ0 : Pe.ℓ Pe.θ0 Pe.η0 = P.ℓ P.θ0 P.η0 := funext (ret_ℓ_truth_q P Dr hR)
  have hsc : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (ret_sc_q P Dr hR a)
  have hγd' : ∀ a, 2 * Pe.γ a ≤ d := hγd
  have hC' : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (Pe.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) Pe.f0R Pe.g0R a a := by rw [hf0, hg0]; exact hC
  have hW' : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) Pe.f0R Pe.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) Pe.f0R Pe.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) Pe.f0R Pe.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)) := by
    rw [hf0, hg0]; exact hW
  have hKt : Tendsto K atTop atTop := periodic_card_tendsto hd Pat hDint hK1 h hh hh0 r lam hfull
  -- information
  obtain ⟨hconv, hinfo⟩ := Pe.cor_verify_b_periodic_paper_ev hd Pat hDi hDb hfr hDint hCB
    (by rw [hℓ0]; exact hdf) (by rw [hℓ0]; exact hbf) (fun a => by rw [hsc, hℓ0]; exact hdg a)
    (fun a => by rw [hsc, hℓ0]; exact hbg a) hγd' K x hx h hh hh1 hh0 r lam hxe hxD hfull hC' hΓ hW' Θ Dd
    (P1ScoreFamily.fieldO Pe K x hx Dd) (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx)
    (P1ScoreFamily.klM' Pe K x hx)
  have hinfoM : InfoAss M := hinfo
  rw [hf0, hg0] at hconv
  have hIp0 : ∀ᶠ n in atTop, ∀ a, 0 < Ip n P.η0 a a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hΓd : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hIp0.mono fun n hn => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hn a)).symm
  have hΓs : Γ.IsSymm := by
    have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  -- the diagonal of `Ĩ^per` is nonnegative for the norming, replaced by `|·|` where it is not needed
  have hΔh0 : ∀ᶠ n in atTop, ∀ a, 0 ≤ Δh n a := hIp0.mono fun n hn a => Real.rpow_nonneg (hn a).le _
  obtain ⟨hρ', hΓn, hpt', hexact'⟩ := Pe.renorm_56b K x hx (g := fun n a => |Δh n a|) (fun n a => abs_nonneg _) hΓd
    (fun a b => (hconv a b).congr' (hΔh0.mono fun n hn => by
      show Δh n a * _ * Δh n b = |Δh n a| * _ * |Δh n b|
      rw [abs_of_nonneg (hn a), abs_of_nonneg (hn b)]))
  have hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1) := fun a => (hρ' a).congr' (hΔh0.mono fun n hn => by
    show |Δh n a| / _ = Δh n a / _; rw [abs_of_nonneg (hn a)]; rfl)
  have hpt : ∀ᶠ n in atTop, ∀ u : Fin q → ℝ,
      p3Loc P.θ0 (M.Δ n) (fun a => ρ n a * u a) = P.θ0 + fun a => Δh n a * u a := by
    filter_upwards [hpt', hΔh0] with n hn h0 u
    have := hn u
    simp only [abs_of_nonneg (h0 _)] at this
    exact this
  have hexact : ∀ᶠ n in atTop, ∀ (η : N) (a b : Fin q), ρ n a * M.E.Γ n η a b * ρ n b =
      Δh n a * Iη n η a b * Δh n b := by
    filter_upwards [hexact', hΔh0] with n hn h0 η a b
    have := hn η a b
    simp only [abs_of_nonneg (h0 _)] at this
    exact this
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hHo : IsOpen Pe.H' := P.H'_open.inter isOpen_ball
  have key : ∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ ball P.η0 R →
      NuisLan_56b M.E ρ Γ H ∧ (M.Dense → Indep_56b Pe.μ0 M.E x Dd Pe.Qf ρ Γ H) ∧ Adapt_56b M.E ρ Γ H :=
    fun H hHc hη₀ hH hHR => Pe.nuisModel_56b hx hHo hDb hxD hK1 hΘ hΘU' hKt hγd' hinfoM hHc hη₀
      (fun η hη => ⟨hH hη, hHR hη⟩) hΓ hΓn hρ
  have h0 := (key {P.η0} isCompact_singleton rfl (singleton_subset_iff.2 P.η0_mem)
    (singleton_subset_iff.2 (mem_ball_self hR))).1 P.η0 rfl
  have hWI : ∀ a b, Tendsto (fun n => Δh n a * Ip n P.η0 a b * Δh n b) atTop (𝓝 (Γ a b)) := hW
  refine ⟨⟨fun a b => ?_, hpt, h0.2.1⟩, fun hC2 hIDp Lω AL hAL hLd hLb Gω hGd hGb => ⟨fun S hS hSm => ?_, ?_⟩,
    fun H hHc hη₀ hH hHR hBH => ?_⟩
  · have h1 := (hconv a b).sub (hW a b)
    rw [sub_self] at h1
    exact h1.congr fun n => by
      show Δh n a * Pe.Iθ K x hx n a b * Δh n b - Δh n a * Ip n P.η0 a b * Δh n b =
        Δh n a * (Pe.Iθ K x hx n a b - Ip n P.η0 a b) * Δh n b
      ring
  · exact P.gdperiodic_mle_paper_53y hR hΘc hΘcv hΘU hΘ hd Pat hDi hDb hfr hDint hC2 hγd hx hK1 h hh hh1 hh0 r lam hxe
      hxD hfull hC hΓ hW hIDp Lω hAL hLd hLb Gω hGd hGb (H := {P.η0}) (singleton_subset_iff.2 P.η0_mem)
      (singleton_subset_iff.2 (mem_ball_self hR)) isCompact_singleton (convex_singleton _) rfl
      (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) (ηs := P.η0) rfl {P.η0} (by simp) S hS hSm
  · intro r₀ k Xr hXr Ac hspan hk DM ξ S hS hSm
    have : ∀ n, IsProbabilityMeasure (DM.Pξ n ξ) := fun n => MeanData.isProbabilityMeasure_Pξ DM n ξ
    have hB2' := P.cor_verify_b_paper_B2 hR hΘc hΘcv hΘU hΘ hd Pat hDi hDb hfr hDint hC2 hγd hx hK1 h hh hh1 hh0 r lam
      hxe hxD hfull hC hΓ hW hIDp Lω hAL hLd hLb Gω hGd hGb (H := {P.η0}) (singleton_subset_iff.2 P.η0_mem)
      (singleton_subset_iff.2 (mem_ball_self hR)) isCompact_singleton (convex_singleton _) rfl
      (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) (ηs := P.η0) rfl
    have hlaw := cor_reml_law_paper_51t P hR hx hΘc hΘcv hΘU hΘ hC2 hDb hxD hK1 hKt hγd hinfoM DM rfl
      (H := {P.η0}) hB2'.2.2.2.2.1 (singleton_subset_iff.2 P.η0_mem) (singleton_subset_iff.2 (mem_ball_self hR))
      (ηs := P.η0) rfl {P.η0} (by simp) ξ DM.meanExt.LA (by simp) S hS hSm id Γ strictMono_id hΓn
    -- change of norming
    have hdiagT : Tendsto (fun n => diagonal (fun a => (ρ n a)⁻¹)) atTop (𝓝 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      rw [← Matrix.diagonal_one]
      exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 fun a => by
        simpa using (hρ a).inv₀ one_ne_zero)
    have hD := AsymptoticStats.TendstoInDistribution.matrix_mulVec_of_tendsto hlaw hdiagT
    have hD' : TendstoInDistribution
        (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun a => (ρ n a)⁻¹)) (WithLp.toLp 2 (S n ω).1)) atTop
        (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) (fun n => DM.Pξ n ξ)
        (multivariateGaussian 0 Γ⁻¹) := hD
    have e1 : (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun a => (ρ n a)⁻¹)) (WithLp.toLp 2 (S n ω).1)) =
        fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a) := by
      funext n ω
      rw [Matrix.toEuclideanCLM_toLp]
      congr 1
      funext a
      simp only [p3Loc, Pi.add_apply, ρ, Matrix.mulVec_diagonal]
      rw [add_sub_cancel_left, inv_div, mul_div_right_comm]
    have e2 : (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) = id := by
      funext ω; simp
    rw [e1, e2] at hD'
    exact hD'
  · obtain ⟨h1, h2, -⟩ := key H hHc hη₀ hH hHR
    refine ⟨fun η hη a b => ?_, h1, fun hDc => h2 (periodic_dense_56b Pat hDc hK1 h hh hh0 r lam hxe hfull)⟩
    have hηR : η ∈ P.toLocal.HR R := ⟨hH hη, hHR hη⟩
    have hℓη : Pe.ℓ Pe.θ0 η = P.ℓ P.θ0 η := funext fun ω =>
      Dr.ℓe_eq R hR (θ := P.toLocal.θ0) (η := η) Dr.θ0_mem hηR ω
    have hDη : ∀ ω, Pe.Dℓ Pe.θ0 η ω = P.Dℓ P.θ0 η ω := fun ω =>
      Dr.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := η) Dr.θ0_mem hηR ω
    have hIex : ∀ a b, Tendsto (fun n => Δh n a * Iη n η a b * Δh n b) atTop (𝓝 (Γ a b)) := fun a b =>
      ((h1 η hη).1.1 a b).congr' (hexact.mono fun n hn => hn η a b)
    obtain ⟨-, hdf', hbf', hdg', hbg'⟩ := hBH η hη
    have hfη : Pe.fηR_56b η = P.fηL_56b η := by
      funext v; show Real.exp (Pe.ℓ Pe.θ0 η _) = _; rw [hℓη]; rfl
    have hgη : Pe.gηR_56b η = P.gηL_56b η := by
      funext a v; show Pe.Dℓ Pe.θ0 η _ _ * Pe.fηR_56b η v = _; rw [hDη, hfη]; rfl
    have hwh := Pe.periodic_whittle_56b hd Pat hDi hDb hfr hDint (η := η) ⟨hH hη, hHR hη⟩ hCB
      (by rw [hℓη]; exact hdf') (by rw [hℓη]; exact hbf') (fun a => by simp only [hℓη, hDη]; exact hdg' a)
      (fun a => by simp only [hℓη, hDη]; exact hbg' a) hγd' K x hx h hh hh0 r lam hxe hxD hfull hC' hΓs hΓd
      (by rw [hf0, hg0]; exact hIex)
    rw [hf0, hg0, hfη, hgη] at hwh
    constructor
    · have h3 := (hwh a b).sub (hWI a b)
      rw [sub_self] at h3
      exact h3.congr fun n => by
        show Δh n a * Ip n η a b * Δh n b - Δh n a * Ip n P.η0 a b * Δh n b = _
        ring
    · have h3 := (hIex a b).sub (hWI a b)
      rw [sub_self] at h3
      exact h3.congr fun n => by ring

end MLEJets.Bridge.P1ScoreLocal'

#print axioms MLEJets.Bridge.P1ScoreLocal'.thm_gdperiodic_paper_56b
