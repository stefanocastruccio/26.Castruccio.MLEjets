import MLEJets.Bridge.P1CorVerifyBPaper
import MLEJets.Bridge.MlRenorm_53y

/-!
# `thm:gdperiodic`, maximum likelihood in the paper's norming `Δ_h`

Paper: `supp/part1.tex` l.445-447 (`thm:gdperiodic`): "If moreover [the analogue of Assumption D] …, the conclusion of
Theorem `thm:mle` holds", i.e. every measurable maximiser satisfies `Δ_h⁻¹(ϑ̂ - ϑ₀) = Γ^{per,-1}Z^h + o_P(1)
⇒ N(0, Γ^{per,-1})` with `Δ_h = diag(Ĩ^per_h)^{-1/2}` (`part3.tex` l.81-85, ML half).

**`gdperiodic_mle_paper_53y`**: under exactly the hypotheses of `cor_verify_b_paper_B2`, for every maximiser
selection over `Θ × H₁` (`H₁ ∈ {{η*}, H}`) with measurable `û` (`ϑ̂ = p3Loc ϑ₀ Δ û`, `Δ = diag(Iₙ)^{-1/2}`), under
`P₀`: `‖Δ_h⁻¹(ϑ̂ - ϑ₀) - Γ^{per,-1}Z^h‖ → 0` in probability with `Z^h = (Δ_h/Δ) ⊙ Zₙ` (`= Δ_h∇ℓₙ`), and
`Δ_h⁻¹(ϑ̂ - ϑ₀) ⇒ N(0, Γ^{per,-1})` (from `cor_verify_b_paper_B2` and `MlRenormR53y.ml_renorm_53y` with
`ρ = Δ/Δ_h → 1`). The REML half of `thm:mle` (review item P-2) is not covered.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
  GaussianLean.Skeleton.LK MLEJets.Periodic MLEJets.Part1Lower GaussianLean.R1 ProbabilityTheory
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower Module MLEJets.MlRenormR53y

variable {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 4000000 in
/-- **`thm:gdperiodic`, ML part of `thm:mle`, in the paper's norming `Δ_h`** (review item P-3); see the module
docstring. Hypotheses: those of `cor_verify_b_paper_B2`. -/
theorem gdperiodic_mle_paper_53y (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    (hC2 : P.ScoreC2)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hIDp : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) /
          Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)‖ ^ 2 - C ≤
        P.BnPerL Pat (h n) θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ‖Lω θ ω‖ ≤ AL * (1 + ‖ω‖)⁻¹)
    (Gω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hGd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1) * Real.exp (P.ℓ θ P.η0 ω')) (Gω θ a ω) ω)
    (hGb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E,
      ‖Gω θ a ω‖ ≤ AL * wN (P.γ a) ‖ω‖ * (1 + ‖ω‖)⁻¹ * Real.exp (P.ℓ θ P.η0 ω))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ Dd (P1ScoreFamily.fieldO (Pe) K x hx Dd)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    let Δh : ℕ → Fin q → ℝ := fun n a =>
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a ^ (-(1 : ℝ) / 2)
    letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
      (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S → (∀ n, Measurable fun ω => (S n ω).1) →
      AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
        ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a) -
          Γ⁻¹ *ᵥ (fun a => (Δh n a / M.Δ n a) * M.E.Z n M.E.η₀ ω a)‖) ∧
      TendstoInDistribution
        (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a))
        atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δh H₁ hH₁ S hS hSm
  obtain ⟨-, hconvh, hconvΔ, -, -, hML, -⟩ := P.cor_verify_b_paper_B2 hR hΘc hΘcv hΘU hΘ hd Pat hD hDb hfr hDi
    hC2 hγd hx hK1 h hh hh1 hh0 r lam hxe hxD hfull hC hΓ hW hIDp Lω hAL hLd hLb Gω hGd hGb hH hHR hHc hHv
    hη₀ hint hηs
  set Ip : ℕ → Fin q → ℝ := fun n a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0L P.g0L a a with hIp
  have hevpos : ∀ᶠ n in atTop, ∀ a, 0 < Ip n a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hevpos.mono fun n hn => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hn a)).symm
  -- `Γₙ → Γ`
  have hΓlink : ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n) :=
    fun n => (Pe).info_scale K x hx ((Pe).Δn K x hx) n (Pe).η0
  have hΓn : Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => (hconvΔ a b).congr fun n => ?_
    show _ = (M.E.Γ n M.E.η₀) a b
    rw [hΓlink, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  -- `ρ = Δ/Δ_h → 1`
  have hIpos : ∀ a, ∀ᶠ n in atTop, 0 < M.I n a a := by
    intro a
    have h1 := hconvh a a
    rw [hdiag] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hpsd : 0 ≤ M.I n a a := (CovData.info_posSemidef _ n _).diag_nonneg
    rcases hpsd.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have h'' : (Pe).Iθ K x hx n a a = 0 := h'.symm
      rw [h''] at hn; simp at hn
  have hρ : ∀ a, Tendsto (fun n => M.Δ n a / Δh n a) atTop (𝓝 1) := by
    intro a
    have h1 := hconvh a a
    rw [hdiag] at h1
    have h2 : Tendsto (fun n => 1 / √(Δh n a * (Pe).Iθ K x hx n a a * Δh n a)) atTop (𝓝 (1 / √1)) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto 1).comp h1) (by simp)
    rw [Real.sqrt_one, div_one] at h2
    refine h2.congr' ((hevpos.and (hIpos a)).mono fun n hn => ?_)
    obtain ⟨hp, hI⟩ := hn
    have hΔh : 0 < Δh n a := Real.rpow_pos_of_pos (hp a) _
    show 1 / √(Δh n a * (Pe).Iθ K x hx n a a * Δh n a) = 1 / √((Pe).Iθ K x hx n a a) / Δh n a
    rw [show Δh n a * (Pe).Iθ K x hx n a a * Δh n a = Δh n a ^ 2 * (Pe).Iθ K x hx n a a by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΔh.le]
    field_simp
  obtain ⟨hexp0, hη⟩ := hML H₁ hH₁ S hS
  obtain ⟨-, hatt⟩ := hη P.η0 hη₀
  obtain ⟨h1, h2⟩ := ml_renorm_53y M.E (fun n v => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n v _)
    hΓ hρ hΓn (fun n ω => (S n ω).1) hSm hexp0 hatt
  have hcoord : ∀ n ω, (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a) =
      fun a => M.Δ n a / Δh n a * (S n ω).1 a := by
    intro n ω; funext a
    simp only [p3Loc, Pi.add_apply]
    rw [add_sub_cancel_left, mul_div_right_comm]
  refine ⟨h1.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_), ?_⟩
  · rw [hcoord]
    simp only [inv_div]
  · have e : (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / Δh n a)) =
        fun n ω => WithLp.toLp 2 (fun a => M.Δ n a / Δh n a * (S n ω).1 a) := by
      funext n ω; rw [hcoord]
    rw [e]
    exact h2

end Main

end P1ScoreLocal'

end MLEJets.Bridge
