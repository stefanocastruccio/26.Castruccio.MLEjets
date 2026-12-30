import MLEJets.Bridge.L2InfoUnifL4
import MLEJets.DeriveP23Info

/-!
# `InfoUnif` at the base point for a Part 2 model from an `L²` representation with unbounded envelopes

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (the information part of `thm:lk-main`(b) at `η* = η₀`, (V3)).

* **`P2IsCovModel.infoUnif_of_l2Rep_L4`** (general): an `L²` representation `R` of `hc.cov` based at `η₀` with
  `LocalM` and `RegL4` gives `M.InfoUnif M.η0` (`L2Rep.infoField_unif_L4`, `P2IsCovModel.infoMatches`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {X : Type*} [MeasurableSpace X]

/-- **The uniform information approximation at `η₀` from an `L²` representation with unbounded envelopes.** -/
theorem P2IsCovModel.infoUnif_of_l2Rep_L4 (hc : P2IsCovModel M Sig dSig SigN dSigN) (hd : hc.cov.IsDeriv)
    {R : L2Rep q (P2Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hW : R.WhitensAt hc.cov.Sig V) (hη : R.η₀ = M.η0) (hL : R.LocalM) (hR : R.RegL4) :
    M.InfoUnif M.η0 := by
  intro T ε hε
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n R.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => by
      have e : R.η₀ = hc.cov.η₀ := hη
      simp [e]
  have hu := L2Rep.infoField_unif_L4 hd hW hL hR hc1 T ε hε
  filter_upwards [hu] with n hn u hu i j
  rw [hc.infoMatches n u M.η0, show M.Γn n M.η0 = hc.cov.info n hc.cov.η₀ from hc.Γn_eq_info n M.η0]
  have := hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j
  rw [hη] at this
  simpa using this

end MLEJets.Bridge
