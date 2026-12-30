import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.P1FieldIvModel
import AsymptoticStats.Rates.Slutsky
import AsymptoticStats.WeakConvergence
import MLEJets.Bridge.LemGdklPaper_53y
import MLEJets.Bridge.MlRenorm_53y

/-!
# `thm:gdmle`(a) in the paper's norming, with the `⇒ N(0,Γ⁻¹)` clause, and `M.Dense` discharged

Paper: `supp/part1.tex` l.309-316 (`thm:gdmle`): "Let Assumptions `ass:design` and `ass:L` hold. (a) Every maximiser
`ϑ̂` of the likelihood of `(Y(t))_{t∈Tₙ}` over `Θ` satisfies `Δₙ⁻¹(ϑ̂ - ϑ₀) = Γ⁻¹Zₙ + o_P(1) ⇒ N(0,Γ⁻¹)`", with the
explicit `Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})` (`gdlanDelta`), `Γ = diag(1, Γ_𝒜)` (`gdlanGamma`) and
`Zₙ = Δₙ∇ℓₙ` of `thm:gdlan`; the domain satisfies `D ⊆ closure(D°)` (`notation.tex` l.18).

Review items G-1, G-2, G-4 (`review_suppB.md`):
* `MlRenormR53y.convP_renorm_53y` (general, `MlRenorm_53y.lean`): if `uₙ - Γₙ⁻¹Zₙ = o_P(1)`, `uₙ = O_P(1)`, `Γₙ → Γ` invertible and `ρₙ → 1`
  (coordinatewise), then `ρₙ ⊙ uₙ - Γ⁻¹(ρₙ⁻¹ ⊙ Zₙ) = o_P(1)` (change of diagonal norming, Slutsky).
* `dense_of_assDesign_53y` (G-4): `ass:design` and `D ⊆ closure(D°)` give the density of the designs in `D`
  (`M.Dense`), so the field clause of `cor_verify_a_paper` holds without that premise.
* **`thm_gdmle_a_paper_53y`** (G-1, G-2, G-4): on the model of `cor_verify_a_paper`, for every maximiser selection over
  `Θ × H₁` (`H₁ = {η*}` or `H`) with measurable `ϑ̂`, under `P₀`:
  - G-1: `‖Δₙ⁻¹(ϑ̂ - ϑ₀) - Γ⁻¹Zₙ^{paper}‖ → 0` in probability, `Zₙ^{paper} = (Δₙ/diag(Iₙ)^{-1/2}) ⊙ Zₙ^{model}`
    (`= Δₙ∇ℓₙ`, since the model's score is `Zₙ^{model} = diag(Iₙ)^{-1/2}∇ℓₙ`);
  - G-2: `Δₙ⁻¹(ϑ̂ - ϑ₀) ⇒ N(0, Γ⁻¹)` (`TendstoInDistribution`);
  - `Γ` positive definite, `M.Dense`, and the field clause (`dist(η̂, argmax L) → 0`) with `M.Dense` discharged.
  Here `ϑ̂ = p3Loc ϑ₀ Δ û` is the estimate in the parameter space, `Δ = diag(Iₙ)^{-1/2}` the model norming.

Not covered here: b2 under `P_{ϑ₀,η}` for `η ≠ η₀` in the paper norming (the model-norm statement
`ExpandsUnder η η` is in `cor_verify_a_paper`), and G-3 (the rest of `thm:jointmle`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.GdmleR53y

open MeasureTheory Filter Topology Matrix AsymptoticStats


variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **G-4**: `ass:design` with `D ⊆ closure(D°)` gives density of the designs `x (n+1)` in `D`. -/
theorem dense_of_assDesign_53y (hd : 0 < d) {D : Set E} {x : ∀ n, Fin n → E}
    (hdes : Part1Lower.AssDesign D x) (hDint : D ⊆ closure (interior D)) :
    ∀ y ∈ D, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ j, dist (x (n + 1) j) y < ε := by
  intro y hy ε hε
  obtain ⟨s, hs, hsy⟩ := Metric.mem_closure_iff.1 (hDint hy) (ε / 2) (half_pos hε)
  obtain ⟨oh, hoh, hev⟩ := hdes {s} isCompact_singleton (Set.singleton_subset_iff.2 hs)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) < 1 / (2 * d) := by positivity
  have hexp : ∀ᶠ n in atTop, oh n < 1 / (2 * d) := (tendsto_order.1 hoh).2 _ hc
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hsm := (tendsto_order.1 hsmall).2 (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hev.and (hexp.and hsm))] with n hn
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin (n + 1) => dist s (x (n + 1) i))
  have hfd : Part1Lower.fillDist {s} (x (n + 1)) = ⨅ i, dist s (x (n + 1) i) := by
    unfold Part1Lower.fillDist; rw [Set.image_singleton, csSup_singleton]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hle : ((n + 1 : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + oh (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / (2 * (d : ℝ)))) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have : 1 / (d : ℝ) = 2 * (1 / (2 * d)) := by field_simp
    linarith
  have hdist : dist s (x (n + 1) i) < ε / 2 := by
    rw [hi, ← hfd]; exact (h1.trans hle).trans_lt h3
  refine ⟨i, (dist_triangle _ s _).trans_lt ?_⟩
  rw [dist_comm] at hdist
  have := dist_comm y s
  linarith

end MLEJets.GdmleR53y

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.GdmleR53y MLEJets.Bridge.GdklR53y MLEJets.MlRenormR53y

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(a), paper form** (G-1, G-2, G-4). Hypotheses: those of `cor_verify_a_paper` and `D ⊆ closure(D°)`.
With `Δₙ = gdlanDelta c_D 𝒜 (n+1)` (the design `x (n+1)` has `n+1` points), `Γ = gdlanGamma 𝒜` (reindexed by
`finSuccEquiv`), `Δ = diag(Iₙ)^{-1/2}` the model norming and `ϑ̂ = p3Loc ϑ₀ Δ û`: `Γ ≻ 0`; for every maximiser
selection over `Θ × H₁`, `H₁ ∈ {{η*}, H}`, with measurable `û`: `Δₙ⁻¹(ϑ̂ - ϑ₀) - Γ⁻¹Zₙ^{paper} → 0` in
`P₀`-probability, `Zₙ^{paper} = (Δₙ/Δ) ⊙ Zₙ`, and `Δₙ⁻¹(ϑ̂ - ϑ₀) ⇒ N(0,Γ⁻¹)` under `P₀`; the designs are dense in
`D` (`M.Dense`); and the field clause of `cor_verify_a_paper` holds without the `M.Dense` premise. -/
theorem thm_gdmle_a_paper_53y (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x) (hDint : Dset ⊆ closure (interior Dset))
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
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    letI : ∀ n, IsProbabilityMeasure (Pb M.E M.E.η₀ n) := fun n =>
      (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 M.E.η₀
    Γ.PosDef ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S → (∀ n, Measurable fun ω => (S n ω).1) →
      -- G-1: `Δₙ⁻¹(ϑ̂ - ϑ₀) = Γ⁻¹Zₙ + o_P(1)` in the paper's norming
      AsymptoticStats.ConvP (Pb M.E M.E.η₀) (fun n ω =>
        ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) -
          Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n M.E.η₀ ω a)‖) ∧
      -- G-2: `⇒ N(0, Γ⁻¹)`
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a))
        atTop id (Pb M.E M.E.η₀) (multivariateGaussian 0 Γ⁻¹)) ∧
    -- G-4
    M.Dense ∧
    ((interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] AsymptoticStats.fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧
        MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q + 1) Pe.μ0 (fun n => x (n + 1)) Lc H S) := by
  intro Pe M cD Γ g
  obtain ⟨hττ, hconv, hinfo, hid, hML, hField⟩ := P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
  set f := finSuccEquiv q
  set A := Part1Lower.gramDir σ
  have hΓpd : Γ.PosDef := (gdlanGamma_posDef A hA (Part1Lower.gramDir_symm σ)).submatrix f.injective
  have hΓdiag : ∀ a, Γ a a = 1 := fun a => gdlanGamma_diag_53y hA (f a)
  -- the model's information and norming along `n ↦ n + 1`
  have hconv' : ∀ a b, Tendsto (fun n => g n a * M.I n a b * g n b) atTop (𝓝 (Γ a b)) :=
    fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)
  have hgpos : ∀ a, ∀ᶠ n in atTop, 0 < g n a ∧ 0 < M.I n a a := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hg0 : 0 ≤ g n a := gdlanDelta_nonneg_53y cD A (n + 1) (f a)
    have hg : 0 < g n a := by
      rcases hg0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hn; simp at hn
    refine ⟨hg, ?_⟩
    by_contra hI; replace hI := not_lt.1 hI
    have : g n a * M.I n a a * g n a ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hg.le hI; nlinarith
    linarith
  have hΔeq : ∀ n a, M.Δ n a = 1 / √(M.I n a a) := fun n a => rfl
  -- `ρₙ = Δ/Δₙ → 1`
  have hρ : ∀ a, Tendsto (fun n => M.Δ n a / g n a) atTop (𝓝 1) := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    have h2 : Tendsto (fun n => 1 / √(g n a * M.I n a a * g n a)) atTop (𝓝 (1 / √1)) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto 1).comp h) (by simp)
    rw [Real.sqrt_one, div_one] at h2
    refine h2.congr' ((hgpos a).mono fun n hn => ?_)
    obtain ⟨hg, hI⟩ := hn
    show _ = M.Δ n a / g n a
    rw [hΔeq, show g n a * M.I n a a * g n a = g n a ^ 2 * M.I n a a by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le]
    field_simp
  -- `Γₙ = diag(Δ) Iₙ diag(Δ) → Γ`
  have hΓlink : ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n) :=
    fun n => Pe.info_scale (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))
      (Pe.Δn (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))) n Pe.η0
  have hΓn : Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := ((hρ a).mul (hconv' a b)).mul (hρ b)
    rw [one_mul, mul_one] at h
    refine h.congr' (((hgpos a).and (hgpos b)).mono fun n hn => ?_)
    obtain ⟨⟨hga, -⟩, ⟨hgb, -⟩⟩ := hn
    show _ = (M.E.Γ n M.E.η₀) a b
    rw [hΓlink, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓpd.det_pos.ne'
  have hDense : M.Dense := dense_of_assDesign_53y hd hdes hDint
  refine ⟨hΓpd, fun H₁ hH₁ S hS hSm => ?_, hDense, hField hDense⟩
  obtain ⟨hexp0, hη⟩ := hML H₁ hH₁ S hS
  obtain ⟨-, hatt⟩ := hη P.η0 hη₀
  obtain ⟨h1, h2⟩ := ml_renorm_53y M.E (fun n v => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n v _)
    hΓpd hρ hΓn (fun n ω => (S n ω).1) hSm hexp0 hatt
  -- the paper coordinates are `ρₙ ⊙ û`
  have hcoord : ∀ n ω, (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) =
      fun a => M.Δ n a / g n a * (S n ω).1 a := by
    intro n ω; funext a
    simp only [p3Loc, Pi.add_apply]
    rw [add_sub_cancel_left, mul_div_right_comm]
  refine ⟨h1.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_), ?_⟩
  · rw [hcoord]
    simp only [inv_div]
  · have e : (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a)) =
        fun n ω => WithLp.toLp 2 (fun a => M.Δ n a / g n a * (S n ω).1 a) := by
      funext n ω; rw [hcoord]
    rw [e]
    exact h2

end MLEJets.Bridge.P1ScoreLocal'
