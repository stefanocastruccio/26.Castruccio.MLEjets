import MLEJets.Bridge.ConcreteP3
import MLEJets.Bridge.L2ConditionsA
import GaussianLean.Elementary.PiLpTransfer
/-!
# Part 3: the local atoms read in `L²(νₙ)` (FinRep fix, `lem:pc-local`)

The finite-form reading of the local atoms of `P3Model` (`finAtoms`, link `P3GridLocalLink`) needs a finite
representation and carries `P3FoldSample` through `mu_le`. Here the same atoms are read on an `L²`
representation `R : L2Rep` (the paper's `V ⊂ L²(C_h)`), sums `∑ⱼ g_j μ_j` becoming integrals `∫ g Π dν`:

* `P3Atoms.withL2Local A R dl Sig`: the atoms `A` with `sigD` (`‖Π∂ₐR_{u,η}Π‖`), `bessel` ((F3) at stage `n`),
  `envL2`, `envL4` (`∫M_a²Π dν`, `∫M_a⁴Π dν`), `envSup` (`sup_{ρ≤A} M_a⁺`), `lowFreq` ((F5) at stage `n`), `envE`
  ((E) at `(u,η)`) and `baseB` ((B) at `η`: an `L²` representation at `(ϑ₀,η)` whitening `Σ(·,η)` with the local
  hypotheses and the regularity `Reg`) replaced by their `L²` readings;
* `P3CovData.l2Local_of_localM`: on `D.toModel (A.withL2Local R dl D.SigU)`, `R.LocalM`, `R.Reg`, `R.HF5 C₀ dl`, `R` whitening
  `Σ` and based at `η₀`, no noise coordinate and `Γₙ → Γ ≻ 0` give `Local ∧ HypF5 ∧ baseB η₀`;
* `P3CovData.hypPcLocal_l2`: the skeleton's `HypPcLocal` for every grid structure on that model.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The local atoms read on an `L²` representation** `R` (dimension `dl` of (F5), covariance `Sig` in the
coordinates `Fin q → ℝ` for (B)); the other atoms are those of `A`. -/
noncomputable def P3Atoms.withL2Local {N : ℕ → ℕ} (A : P3Atoms q r N) (R : L2Rep q (P3Vec r) N X) (dl : ℕ)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) : P3Atoms q r N :=
  { A with
    sigD := fun n u η a => ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp η)‖
    bessel := fun n => ∀ (g : X → ℝ) (B : ℝ), BddSymb (R.ν n) g B →
      ∑ i, ∑ l, l2Mat (R.ν n) (R.φ n) g i l ^ 2 ≤ ∫ x, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ∧
        (l2Mat (R.ν n) (R.φ n) g).trace = ∫ x, g x * chrW (R.φ n) x ∂R.ν n
    envL2 := fun n a => ∫ x, R.M n a x ^ 2 * chrW (R.φ n) x ∂R.ν n
    envL4 := fun n a => ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n
    envSup := fun n a A => ⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0
    lowFreq := fun n C₀ => 0 ≤ C₀ ∧ ∀ A : ℝ, 1 ≤ A →
      (∀ (g : X → ℝ) (B : ℝ), 0 ≤ B → (∀ x, R.ρ n x ≤ A → |g x| ≤ B) →
        ∫ x in {x | R.ρ n x ≤ A}, |g x| * chrW (R.φ n) x ∂R.ν n ≤ C₀ * A ^ dl * B) ∧
      (∀ g : X → ℝ, Integrable (fun x => g x ^ 2) ((R.ν n).restrict {x | A < R.ρ n x}) →
        ∫ x in {x | A < R.ρ n x}, g x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤
          C₀ * ∫ x in {x | A < R.ρ n x}, g x ^ 2 ∂R.ν n)
    envE := fun n u η => R.Ept n u.ofLp η
    baseB := fun η => ∃ (R' : L2Rep q (P3Vec r) N X) (V' : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ),
      (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = Sig n 0 η ∧
        ∀ u, (V' n)⁻¹ * Sig n u η * ((V' n)⁻¹)ᵀ = 1 + R'.E n u) ∧ R'.LocalM ∧ R'.Reg ∧
      ∀ n a, AEStronglyMeasurable (R'.M n a) (R'.ν n) }

namespace P3CovData

variable (D : P3CovData q r)

/-- The covariance in the coordinates `Fin q → ℝ`. -/
noncomputable def SigU (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) : Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ :=
  D.Sig n (WithLp.toLp 2 u) η

variable {D}

/-- **`lem:pc-local`, `L²` reading**: for the model whose local atoms are read on `R`, the local hypotheses `R.LocalM`
and (F5) of `R`, with `R` based at `η₀` and whitening `Σ`, no noise coordinate and `Γₙ → Γ ≻ 0`, give the local
hypotheses, (F5) and (B) at `η₀` of the skeleton. -/
theorem l2Local_of_localM (A : P3Atoms q r D.N) {R : L2Rep q (P3Vec r) D.N X} {dl : ℕ} {C₀ : ℝ}
    {W : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} (hη : R.η₀ = D.η0) (hnoise : D.noise = none)
    (hwh : R.WhitensCov D.SigU W) (hL : R.LocalM) (hR : R.Reg) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (h5 : R.HF5 C₀ dl) (nobs : ℕ → ℝ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hΓn : Tendsto (fun n => (D.toModel (A.withL2Local R dl D.SigU)).Γn n D.η0) atTop (𝓝 Γ)) :
    (D.toModel (A.withL2Local R dl D.SigU)).Local nobs ∧ (D.toModel (A.withL2Local R dl D.SigU)).HypF5 ∧
      (D.toModel (A.withL2Local R dl D.SigU)).baseB D.η0 := by
  obtain ⟨hF2, ⟨-, ⟨C2, hC2⟩, hL4, hS⟩, hE⟩ := id hL
  obtain ⟨c', C', hc', hEig⟩ := P3_eig_of_tendsto hΓn hΓ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨C₀, h5.2.mono fun n hn => ⟨h5.1, hn⟩⟩, ⟨R, W, fun n => ?_, ?_⟩⟩
  · intro T a ε hε
    filter_upwards [hF2 T ε hε] with n hn u hu η hηs
    rw [Set.mem_singleton_iff.1 hηs]
    show ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp D.η0)‖ ≤ ε
    rw [← hη]
    exact hn _ ((norm_ofLp_le_euclid u).trans hu) R.η₀ rfl a
  · exact Eventually.of_forall fun n => R.hF3 n
  · refine ⟨c', max C' C2, hc', hEig.mono fun n hn u => ⟨(hn u).1, (hn u).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩, fun a _ => ⟨?_, hL4 a, fun A => ?_⟩,
      fun e he => by
        change D.noise = some e at he
        rw [hnoise] at he; exact absurd he (by simp)⟩
    · exact hC2.mono fun n hn => (hn a).trans (le_max_right _ _)
    · refine Metric.tendsto_nhds.2 fun ε hε => (hS a A (ε / 2) (by positivity)).mono fun n hn => ?_
      rw [Real.dist_eq, sub_zero]
      have h0 : 0 ≤ ⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0 :=
        Real.iSup_nonneg fun _ => le_max_right _ _
      have h1 : (⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0) ≤ ε / 2 :=
        Real.iSup_le (fun x => max_le (hn x.1 x.2) (by positivity)) (by positivity)
      show |⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0| < ε
      rw [abs_of_nonneg h0]; linarith
  · intro T
    filter_upwards [hE T] with n hn u hu η hηs
    rw [Set.mem_singleton_iff.1 hηs]
    show R.Ept n u.ofLp D.η0
    rw [← hη]
    refine hn _ ?_ R.η₀ rfl
    simp only [P3Model.ball, Metric.mem_closedBall, dist_zero_right] at hu ⊢
    exact (norm_ofLp_le_euclid u).trans hu
  · obtain ⟨h1, h2, h3⟩ := hwh n
    refine ⟨h1, by rw [← hη]; exact h2, fun u => ?_⟩
    rw [← hη]; exact h3 u R.η₀
  · exact ⟨hL, hR, hMm⟩

/-- **`HypPcLocal`** (`lem:pc-local`, known smoothness) on the model whose local atoms are read on `R`, for every grid
structure `G`: Assumption C2 supplies `Γ ≻ 0`. -/
theorem hypPcLocal_l2 (A : P3Atoms q r D.N) {R : L2Rep q (P3Vec r) D.N X} {dl : ℕ} {C₀ : ℝ}
    {W : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} (hη : R.η₀ = D.η0) (hnoise : D.noise = none)
    (hwh : R.WhitensCov D.SigU W) (hL : R.LocalM) (hR : R.Reg) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    (h5 : R.HF5 C₀ dl)
    (G : P3Grid (D.toModel (A.withL2Local R dl D.SigU))) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    G.HypPcLocal nobs Γ := fun _ _ hC2 hΓn =>
  l2Local_of_localM A hη hnoise hwh hL hR hMm h5 nobs hC2.2 hΓn

end P3CovData

end MLEJets.Bridge
