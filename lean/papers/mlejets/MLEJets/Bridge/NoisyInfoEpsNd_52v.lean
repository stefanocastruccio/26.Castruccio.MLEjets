import MLEJets.Bridge.NoisyScaleKL_52v

/-!
# `ass:infoeps` (`InfoEpsJet`) from `ass:nlnondeg` on prop:nlorders designs

`InfoEpsJet` (the jet diagonal clause and the eigenvalue clause of `ass:infoeps`) is a hypothesis of the noisy
theorems (`thm_part2_ab_paper_52f`, `noisy_bvm_lin_paper_52h`, `semipar_noisy_ii_*`). Here it is derived for any family
satisfying `ass:nlnondeg` at the truth (`NlNondegAt`) on designs without large gaps (prop:nlorders' class
`QuasiUnifK2`: locations in a bounded set, repeats allowed, fill distance `≤ CKₙ^{-1/d}` on a set with nonempty
interior), from `noisy_hinfo_rep` (diagonal) and `noisy_eigBdd_eta_K2` at `η = η₀` (eigenvalues of `Γₙ`).

* **`infoEpsJet_of_nlNondeg_52v`**;
* `nlNondegAt_congr_52v`: `NlNondegAt` only depends on `log f` and the score at `(ϑ₀,η)` and on the orders `γ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.NoisyScaleR52v

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {q r d : ℕ}

/-- **`ass:infoeps` from `ass:nlnondeg`** on prop:nlorders designs (`QuasiUnifK2`, repeats allowed). -/
theorem infoEpsJet_of_nlNondeg_52v (Q : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * Q.γ j ≤ d) (hnd : Q.NlNondegAt Q.η0) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    Q.InfoEpsJet K x σ0sq := by
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  obtain ⟨a1, a2, a3, a4, a5⟩ := hnd
  refine ⟨Q.noisy_hinfo_rep K x σ0sq hσ hd hγd a1 a2 a3 a4 a5 hDi hK hfill, ?_⟩
  obtain ⟨c, C, hc, hev⟩ := Q.noisy_eigBdd_eta_K2 K x σ0sq hσ hd hγd a1 a2 a3 a4 a5 hDi hK hfill hD hxD
    Q.η0_mem a1 a2 a3 a4 a5
  refine ⟨c, hc, hev.mono fun n hn u => ?_⟩
  set I := Q.rawInfo K x σ0sq n with hI
  have hΓ : (Q.noisyCov K x (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n Q.η0 =
      diagonal (Q.natΔ K x σ0sq n) * I * diagonal (Q.natΔ K x σ0sq n) := by
    ext a b
    have h1 := (Q.noisyCov K x (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) σ0sq hσ).covData_info (P2Atoms.triv (q + 1) r K) n a b
    rw [Q.noisy_info_eq K x σ0sq hσ (Q.natΔ K x σ0sq) (Q.natΔ_pos K x σ0sq) (P2Atoms.triv (q + 1) r K) n] at h1
    rw [mul_diagonal, diagonal_mul]
    refine h1.trans ?_
    show Q.natΔ K x σ0sq n a * Q.natΔ K x σ0sq n b * I a b = Q.natΔ K x σ0sq n a * I a b * Q.natΔ K x σ0sq n b
    ring
  have hpos : ∀ a, 0 < I a a := by
    intro a
    have h := (hn (Pi.single a 1)).1
    simp only [LK.quad, hΓ] at h
    have e2 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
        ((diagonal (Q.natΔ K x σ0sq n) * I * diagonal (Q.natΔ K x σ0sq n)) *ᵥ Pi.single a 1) = Q.natΔ K x σ0sq n a * I a a * Q.natΔ K x σ0sq n a := by
      simp [mulVec_single, diagonal_mul, mul_diagonal]
    have e1 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
    rw [e1, e2] at h
    by_contra hle
    push Not at hle
    have hΔa := Q.natΔ_pos K x σ0sq n a
    have : Q.natΔ K x σ0sq n a * I a a * Q.natΔ K x σ0sq n a ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hΔa.le hle
      nlinarith
    linarith
  have hδ : (fun a => 1 / Real.sqrt (I a a)) = Q.natΔ K x σ0sq n := by
    funext a
    have h' : 0 < Q.rawInfo K x σ0sq n a a := hpos a
    simp only [natΔ, h', ite_true, one_div, hI]
  have h := (hn u).1
  simp only [LK.quad, hΓ] at h
  rw [← hδ] at h
  exact h

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **`ass:nlnondeg` depends only on `log f`, the score at `(ϑ₀,η)` and the orders.** -/
theorem nlNondegAt_congr_52v {Q Q' : P1ScoreFamily q (P2Vec r) d} {η η' : P2Vec r} (hγ : Q'.γ = Q.γ)
    (hℓ : ∀ ω, Q'.ℓ Q'.θ0 η' ω = Q.ℓ Q.θ0 η ω)
    (hD : ∀ ω b, Q'.Dℓ Q'.θ0 η' ω (Pi.single b 1) = Q.Dℓ Q.θ0 η ω (Pi.single b 1))
    (h : Q.NlNondegAt η) : Q'.NlNondegAt η' := by
  have e1 : (fun ω => Real.exp (Q'.ℓ Q'.θ0 η' ω)) = fun ω => Real.exp (Q.ℓ Q.θ0 η ω) := by
    funext ω; rw [hℓ]
  have e2 : ∀ b, (fun ω => Q'.Dℓ Q'.θ0 η' ω (Pi.single b 1)) = fun ω => Q.Dℓ Q.θ0 η ω (Pi.single b 1) := by
    intro b; funext ω; rw [hD]
  unfold NlNondegAt at h ⊢
  simp only [e1, e2, hγ, hD]
  exact h

end MLEJets.Bridge.NoisyScaleR52v
