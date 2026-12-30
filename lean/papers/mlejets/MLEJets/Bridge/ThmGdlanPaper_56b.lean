import MLEJets.Bridge.NuisRenorm_56b
import MLEJets.Bridge.ThmGdmlePaper_53y

/-!
# `thm:gdlan` (universal local asymptotic normality), the whole theorem

Paper: `supp/part1.tex` l.297-305. Clause map of **`P1ScoreLocal'.thm_gdlan_paper_56b`** (paper norming
`Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})` = `gdlanDelta c_D 𝒜 n`, `Γ = diag(1, Γ_𝒜)` = `gdlanGamma 𝒜`):
* (a) `I_{n,ττ} = n/2` and `ΔₙIₙΔₙ → Γ` entrywise, `Γ ≻ 0`;
* (b) `log dP_{ϑ₀+Δₙuₙ}/dP_{ϑ₀} = uₙᵀZₙ - ½uₙᵀΓuₙ + o_P(1)` for bounded `uₙ`, and `Zₙ ⇒ N(0,Γ)`;
* (c) for every compact `H ∋ η₀` of nuisance values: the conclusions of `thm:nuislan` (`NuisLan_56b`), of
  `thm:indep` (`Indep_56b`) and of `cor:adaptive`(a)-(b) (`Adapt_56b`), with `Δₙ` and `Γ` above; and
  `ΔₙIₙ(η)Δₙ → Γ` for the Fisher information `Iₙ(η)` at `(ϑ₀,η)`.

`Zₙ(η) = Δₙ∇ℓₙ(ϑ₀,η)` is `ρₙ ⊙ (model score)`, `ρₙ = Δₙ/diag(Iₙ)^{-1/2}`, and the model point `ρₙ⊙u` is
`ϑ₀ + Δₙu` (conjunct on `p3Loc`). The model `M` of (b), (c) is the design with `n + 1` points.

Hypotheses. `ass:L`(i)-(ii) near `ϑ₀` and `ass:H`(i), (ii) uniformly in the nuisance are the fields of
`P : P1ScoreLocal'` (`U` a neighbourhood of `ϑ₀`, `H'` open convex) and `hdiff, hgrad, hℓd, hℓb` (the `ω`-gradients,
needed at the truth only); `hu, hγ0, hγ`: `f = e^τg_θ`, orders `0` and `d/2`; `σ, …, hA`: `ass:L`(iii); `hdes`:
`ass:design`. No identifiability (`ass:L`(iv)), no `ass:L` on the whole of `Θ`. `Θ`, `R` only name the model (any
compact convex neighbourhood of `ϑ₀` in `U`; `H ⊆ B(η₀,R)`). `D ⊆ closure(D°)` (`supp/notation.tex`) is used for
`thm:indep` only (density of the points in `D`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.GdmleR53y MLEJets.Bridge.GdklR53y MLEJets.Shared56b

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`thm:gdlan`, (a), (b), (c)**; clause map and hypotheses in the module docstring. -/
theorem thm_gdlan_paper_56b (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    [FiniteDimensional ℝ N]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {Θ : Set (Fin (q + 1) → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {Mσ : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ Mσ)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let Δ : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q a)
    let ρ : ℕ → Fin (q + 1) → ℝ := fun n a => Δ (n + 1) a / M.Δ n a
    -- (a)
    ((∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
      (∀ a b, Tendsto (fun n => Δ n a * Pe.Iθ (fun n => n) x hx n a b * Δ n b) atTop (𝓝 (Γ a b))) ∧ Γ.PosDef) ∧
    -- the model point `ρₙ⊙u` is `ϑ₀ + Δₙu`
    (∀ᶠ n in atTop, ∀ u : Fin (q + 1) → ℝ,
      p3Loc P.θ0 (M.Δ n) (fun a => ρ n a * u a) = P.θ0 + fun a => Δ (n + 1) a * u a) ∧
    -- (b)
    ((∀ u : ℕ → Fin (q + 1) → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
        ConvP (Pb M.E M.E.η₀) (fun n ω => (M.E.L n (fun a => ρ n a * u n a) M.E.η₀ ω - M.E.L n 0 M.E.η₀ ω) -
          (u n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) - quad Γ (u n) / 2))) ∧
      ∀ (_hP : ∀ n u, IsProbabilityMeasure (M.E.P n u M.E.η₀)),
        TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * M.E.Z n M.E.η₀ ω a)) atTop id
          (fun n => M.E.P n 0 M.E.η₀) (multivariateGaussian 0 Γ)) ∧
    -- (c)
    ∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
      (∀ η ∈ H, ∀ a b, Tendsto (fun n => Δ (n + 1) a *
        Pe.IθAt_56b (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) n η a b * Δ (n + 1) b) atTop
          (𝓝 (Γ a b))) ∧
      NuisLan_56b M.E ρ Γ H ∧
      (Dset ⊆ closure (interior Dset) → Indep_56b Pe.μ0 M.E (fun n => x (n + 1)) Dset Pe.Qf ρ Γ H) ∧
      Adapt_56b M.E ρ Γ H := by
  intro Pe M cD Γ Δ ρ
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcD : 0 < cD := by positivity
  obtain ⟨hττ, hconv, -⟩ := Pe.cor_verify_a_multi hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) Θ Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  set f := finSuccEquiv q
  set A := Part1Lower.gramDir σ
  have hΓpd : Γ.PosDef := (gdlanGamma_posDef A hA (Part1Lower.gramDir_symm σ)).submatrix f.injective
  have hΓdiag : ∀ a, Γ a a = 1 := fun a => gdlanGamma_diag_53y hA (f a)
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  have hxD' : ∀ n j, x' n j ∈ Dset := fun n j => hxD (n + 1) j
  have hconv' : ∀ a b, Tendsto (fun n => Δ (n + 1) a * Pe.Iθ K x' hx' n a b * Δ (n + 1) b) atTop (𝓝 (Γ a b)) :=
    fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)
  have hinfo : InfoAss M :=
    Pe.infoAss_gdlanDelta hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) 1 (fun n => rfl) hγ0' hγ'
      hcD hA (Part1Lower.gramDir_symm σ) (fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)) _ Dset _ _ _ _
  obtain ⟨hρ, hΓn, hpt, hexact⟩ := Pe.renorm_56b K x' hx' (g := fun n a => Δ (n + 1) a)
    (fun n a => gdlanDelta_nonneg_53y cD A (n + 1) (f a)) hΓdiag hconv'
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · show 2 * P.γ 0 ≤ d
      rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ j.succ ≤ d
      rw [hγ j]; linarith
  have hHo : IsOpen Pe.H' := P.H'_open.inter Metric.isOpen_ball
  have key : ∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
      NuisLan_56b M.E ρ Γ H ∧ (M.Dense → Indep_56b Pe.μ0 M.E x' Dset Pe.Qf ρ Γ H) ∧ Adapt_56b M.E ρ Γ H :=
    fun H hHc hη₀ hH hHR => Pe.nuisModel_56b hx' hHo hD hxD' hK hΘ hΘU' hKt hγd hinfo hHc hη₀
      (fun η hη => ⟨hH hη, hHR hη⟩) hΓpd hΓn hρ
  have h0 := (key {P.η0} isCompact_singleton rfl (singleton_subset_iff.2 P.η0_mem)
    (singleton_subset_iff.2 (Metric.mem_ball_self hR))).1 P.η0 rfl
  refine ⟨⟨hττ, hconv, hΓpd⟩, hpt, h0.2.1, fun H hHc hη₀ hH hHR => ?_⟩
  obtain ⟨h1, h2, h3⟩ := key H hHc hη₀ hH hHR
  refine ⟨fun η hη a b => ((h1 η hη).1.1 a b).congr' (hexact.mono fun n hn => hn η a b), h1,
    fun hDint => h2 (dense_of_assDesign_53y hd hdes hDint), h3⟩

end MLEJets.Bridge.P1ScoreLocal'

#print axioms MLEJets.Bridge.P1ScoreLocal'.thm_gdlan_paper_56b
