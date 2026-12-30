import MLEJets.Bridge.ConcreteP2
import MLEJets.Bridge.L2LogEnvelope
import GaussianLean.Elementary.PiLpTransfer

/-!
# Part 2: the local atoms read in `L²(νₙ)`, with a noise coordinate

The Part 2 analogue of `P3Atoms.withL2Local` / `P3CovData.l2Local_of_localM` (`P3L2LocalAtoms`). The atoms of a
`P2Atoms` record are abstract; reading the local ones on an `L²` representation `R` makes the skeleton's local
hypotheses `Local ∧ HypF5` provable from the `L²` forms. Differences with Part 3: the noise coordinate is allowed
((F4)'s noise clause `Δₙₑ²nobs ≤ C`, `Δₙₑ → 0` is an input), and the eigenvalues of `Γₙ` are taken directly (as in
`ass:infoeps`, `P2Design.InfoEps`), not from `Γₙ → Γ ≻ 0`.

* `P2Atoms.withL2Local A R dl`: `sigD`, `bessel`, `envL2`, `envL4`, `envSup`, `lowFreq`, `envE` read on `R`;
* **`P2GaussCovData.l2Local_of_localM`**: `Local nobs ∧ HypF5` on `D.toModel (A.withL2Local R dl)` from `R.LocalM`,
  `R.HF5 C₀ dl`, `R` based at `η₀`, the eigenvalue bounds of `Γₙ` and the noise clause;
* **`P2GaussCovData.hypNlBetaLocal_of_l2`**: the skeleton's `HypNlBetaLocal nobs H` (`prop:nlbeta`(b)) for any design
  record on that model, from the same inputs and, at each `η ∈ H`, the remaining (non-local) atoms of `A` in (c):
  spectral bounds at `(0,η)`, (N) first order on `[η₀,η]`, (B) at `η`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **The local atoms read on an `L²` representation** `R` (dimension `dl` of (F5)); the other atoms are those of
`A`. -/
noncomputable def P2Atoms.withL2Local {N : ℕ → ℕ} (A : P2Atoms q r N) (R : L2Rep q (P2Vec r) N X) (dl : ℕ) :
    P2Atoms q r N :=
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
    envE := fun n u η => R.Ept n u.ofLp η }

namespace P2GaussCovData

variable {D : P2GaussCovData q r}

/-- **Local hypotheses and (F5) from the `L²` forms, with a noise coordinate**: for the model whose local atoms are
read on `R` (based at `η₀`), `R.LocalM` (which allows unbounded envelopes: `localM_of_logBounds`), (F5) of `R`, the
eigenvalues of `Γₙ` in `[c,C]` and the noise clause `Δₙₑ²nobs ≤ C`, `Δₙₑ → 0` give `Local nobs ∧ HypF5`. -/
theorem l2Local_of_localM (A : P2Atoms q r D.N) {R : L2Rep q (P2Vec r) D.N X} {dl : ℕ} {C₀ : ℝ}
    (hη : R.η₀ = D.η0) (hL : R.LocalM) (h5 : R.HF5 C₀ dl) (nobs : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn ((D.toModel (A.withL2Local R dl)).Γn n D.η0) c C)
    {Cn : ℝ} (hnoise : ∀ e, D.noise = some e → (∀ᶠ n in atTop, D.Δ n e ^ 2 * nobs n ≤ Cn) ∧
      Tendsto (fun n => D.Δ n e) atTop (𝓝 0)) :
    (D.toModel (A.withL2Local R dl)).Local nobs ∧ (D.toModel (A.withL2Local R dl)).HypF5 := by
  obtain ⟨hF2, ⟨-, ⟨C2, hC2⟩, hL4, hS⟩, hE⟩ := id hL
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨C₀, h5.2.mono fun n hn => ⟨h5.1, hn⟩⟩⟩
  · intro T a ε hε
    filter_upwards [hF2 T ε hε] with n hn u hu η hηs
    rw [Set.mem_singleton_iff.1 hηs]
    show ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp D.η0)‖ ≤ ε
    rw [← hη]
    exact hn _ ((norm_ofLp_le_euclid u).trans hu) R.η₀ rfl a
  · exact Eventually.of_forall fun n => R.hF3 n
  · refine ⟨c, max C (max C2 Cn), hc, hEig.mono fun n hn u => ⟨(hn u).1, (hn u).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩, fun a _ => ⟨?_, hL4 a, fun A => ?_⟩,
      fun e he => ?_⟩
    · exact hC2.mono fun n hn => (hn a).trans ((le_max_left _ _).trans (le_max_right _ _))
    · refine Metric.tendsto_nhds.2 fun ε hε => (hS a A (ε / 2) (by positivity)).mono fun n hn => ?_
      rw [Real.dist_eq, sub_zero]
      have h0 : 0 ≤ ⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0 :=
        Real.iSup_nonneg fun _ => le_max_right _ _
      have h1 : (⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0) ≤ ε / 2 :=
        Real.iSup_le (fun x => max_le (hn x.1 x.2) (by positivity)) (by positivity)
      show |⨆ x : {x : X // R.ρ n x ≤ A}, max (R.M n a x) 0| < ε
      rw [abs_of_nonneg h0]; linarith
    · obtain ⟨h1, h2⟩ := hnoise e he
      exact ⟨h1.mono fun n hn => hn.trans ((le_max_right _ _).trans (le_max_right _ _)), h2⟩
  · intro T
    filter_upwards [hE T] with n hn u hu η hηs
    rw [Set.mem_singleton_iff.1 hηs]
    show R.Ept n u.ofLp D.η0
    rw [← hη]
    refine hn _ ?_ R.η₀ rfl
    simp only [P2Model.ball, Metric.mem_closedBall, dist_zero_right] at hu ⊢
    exact (norm_ofLp_le_euclid u).trans hu

/-- **`prop:nlbeta`(b) (`HypNlBetaLocal`) from the `L²` forms** (log envelopes allowed through `R.LocalM`,
`L2Rep.localM_of_logBounds`): for the model whose local atoms are read on `R`, any design record, and `H` on which the
non-local atoms of (c) hold. -/
theorem hypNlBetaLocal_of_l2 (A : P2Atoms q r D.N) {R : L2Rep q (P2Vec r) D.N X} {dl : ℕ} {C₀ : ℝ}
    (hη : R.η₀ = D.η0) (hL : R.LocalM) (h5 : R.HF5 C₀ dl) (nobs : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn ((D.toModel (A.withL2Local R dl)).Γn n D.η0) c C)
    {Cn : ℝ} (hnoise : ∀ e, D.noise = some e → (∀ᶠ n in atTop, D.Δ n e ^ 2 * nobs n ≤ Cn) ∧
      Tendsto (fun n => D.Δ n e) atTop (𝓝 0))
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ D.η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (D.toModel (A.withL2Local R dl))) :
    Ds.HypNlBetaLocal nobs H := fun _ _ => by
  have hloc := l2Local_of_localM A hη hL h5 nobs hc hEig hnoise
  exact ⟨hloc.1, hloc.2, fun η hηH => ⟨hloc.1, hloc.2, (hH η hηH).1, (hH η hηH).2.1, (hH η hηH).2.2⟩⟩

end P2GaussCovData

end MLEJets.Bridge
