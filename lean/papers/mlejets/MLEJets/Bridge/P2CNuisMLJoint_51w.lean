import MLEJets.Bridge.P2CNuisMLStarFin_51p

/-!
# `thm:part2`(c): maximum likelihood with the nuisance maximised jointly over a finite nuisance set

Main text `thm:part2` (`sections/part2.tex` l.20–41); clause (b) l.34–35 ("with the nuisance fixed or maximised
jointly"), clause (c) l.36–37.

* `P2Model.expand_of_finite_pieces`: generic. If every value of `ϑ̂ₙ(ω)` equals the value of one of finitely many
  estimators `T_i`, each of which satisfies `Expand T_i η`, then `Expand ϑ̂ η`.
* **`affFamilyK_nlbeta_c_joint_51w`**: for the (c) model (`affModelK`, `d ≤ 3`, prop:nlorders designs), every exact
  JOINT maximiser `(ϑ̂, η̂)` of the likelihood over the paper's raw `Θ × H₁ × S` that is a statistic of the stage data
  is efficient under `P₀`, for every FINITE nuisance set `H₁` (any values, `η₀ ∈ H₁` not required) on which the
  likelihood restricted to each slice `Θ × {η*} × S` has a stage-statistic maximiser. The proof patches the joint
  maximiser into one fixed-`η*` maximiser per `η* ∈ H₁` and applies `affFamilyK_nlbeta_c_star_51p` to each.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix
open AsymptoticStats (ConvP BddP)

namespace P2Model

variable {q r : ℕ} (M : P2Model q r)

/-- **Finite patching of expansions.** -/
theorem expand_of_finite_pieces {ι : Type*} (S : Finset ι) {η : P2Vec r} {uh : ℕ → M.Ω → P2Vec q}
    (T : ι → ℕ → M.Ω → P2Vec q) (hT : ∀ i ∈ S, M.Expand (T i) η)
    (hcov : ∀ n ω, ∃ i ∈ S, uh n ω = T i n ω) : M.Expand uh η := by
  unfold P2Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm]
  have hT' : ∀ i ∈ S, ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM η)
      (fun n ω => ‖T i n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω)‖) := fun i hi =>
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (hT i hi)
  refine (ConvP.sum S hT').of_abs_le fun n ω => ?_
  obtain ⟨i, hi, he⟩ := hcov n ω
  rw [abs_norm, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _), he]
  exact Finset.single_le_sum (f := fun j => ‖T j n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω)‖)
    (fun j _ => norm_nonneg _) hi

end P2Model

end MLEJets.Bridge

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix
open AsymptoticStats (ConvP BddP)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), maximum likelihood with the nuisance maximised JOINTLY over a finite set `H₁`, `d ≤ 3`.** On
prop:nlorders designs, with the paper's raw parameter set `Θr` (inside a box, truth in its interior), every exact
joint maximiser `(ϑ̂, η̂)` of the likelihood over `Θr × H₁` (`H₁` finite, any values) whose two components are
statistics of the stage data is efficient under `P₀`, provided each slice `Θr × {η*}`, `η* ∈ H₁`, has a stage-statistic
maximiser (e.g. `Θr` compact). -/
theorem affFamilyK_nlbeta_c_joint_51w (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) (H₁ : Finset (P2Vec r)) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∀ ηs ∈ H₁, ∃ u0 e0, M.IsMax M.L U {ηs} u0 e0 ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat u0) →
    ∀ uh eh, M.IsMax M.L U (H₁ : Set (P2Vec r)) uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh →
      M.Expand uh M.η0 := by
  intro M U hex uh eh hmax hstu hste
  classical
  -- one fixed-`η*` maximiser per slice
  let u0 : P2Vec r → ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (2 + 1) := fun ηs =>
    if h : ηs ∈ H₁ then Classical.choose (hex ηs h) else uh
  have hu0 : ∀ ηs ∈ H₁, (∃ e0, M.IsMax M.L U {ηs} (u0 ηs) e0) ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat (u0 ηs) := fun ηs h => by
    have hc := Classical.choose_spec (hex ηs h)
    obtain ⟨e0, he0⟩ := hc
    have e : u0 ηs = Classical.choose (hex ηs h) := dite_eq_left h
    rw [e]
    exact ⟨⟨e0, he0.1⟩, he0.2⟩
  -- the patched estimators
  let T : P2Vec r → ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (2 + 1) := fun ηs n ω =>
    if eh n ω = ηs then uh n ω else u0 ηs n ω
  have hTmax : ∀ ηs ∈ H₁, M.IsMax M.L U {ηs} (T ηs) (fun _ _ => ηs) := fun ηs h n ω => by
    obtain ⟨⟨e0, he0⟩, -⟩ := hu0 ηs h
    by_cases hc : eh n ω = ηs
    · obtain ⟨h1, h2, h3⟩ := hmax n ω
      simp only [T, ite_eq_left hc]
      refine ⟨h1, rfl, fun u hu η hη => ?_⟩
      rw [Set.mem_singleton_iff] at hη
      subst hη
      have := h3 u hu η h
      rw [hc] at this; exact this
    · obtain ⟨h1, h2, h3⟩ := he0 n ω
      rw [Set.mem_singleton_iff] at h2
      simp only [T, ite_eq_right hc]
      refine ⟨h1, rfl, fun u hu η hη => ?_⟩
      have := h3 u hu η hη
      rw [h2] at this; exact this
  have hTst : ∀ ηs ∈ H₁, (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat (T ηs) :=
    fun ηs h n ω ω' hω => by
      obtain ⟨-, hs0⟩ := hu0 ηs h
      simp only [T]
      rw [hste n ω ω' hω, hstu n ω ω' hω, hs0 n ω ω' hω]
  have hTexp : ∀ ηs ∈ H₁, M.Expand (T ηs) M.η0 := fun ηs h =>
    affFamilyK_nlbeta_c_star_51p a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill
      hcK' hKn w Cn hw hCn hCh Θr hblo hbhi hbW hslo hΘr hΘ0 ηs (T ηs) (fun _ _ => ηs) (hTmax ηs h) (hTst ηs h)
  refine P2Model.expand_of_finite_pieces M H₁ T hTexp fun n ω => ⟨eh n ω, (hmax n ω).2.1, ?_⟩
  simp only [T, ite_eq_left rfl]

end MLEJets.NlBetaW
