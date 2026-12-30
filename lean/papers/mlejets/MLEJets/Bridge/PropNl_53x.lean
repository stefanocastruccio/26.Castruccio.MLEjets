import MLEJets.Bridge.LocalTruth_53x
import MLEJets.Bridge.NlNoiseRates_53x
import MLEJets.Bridge.NoisyHypsWitness_52v
import MLEJets.Part2WitnessSharp

/-!
# `prop:nlboundary`, `prop:nlorders`, `prop:nlnoise` for the paper's family (review C: B1, O1, N1–N4)

Paper: supp/part2.tex l.92–123. All three propositions concern the Fisher information of the noisy data at the truth.
They are stated here for the paper's family `P : P1ScoreLocal' q (P2Vec r) d` (`ass:ellip` + `ass:score`(a) on
`U × H'`; B1), with the information `P.rawInfo_53x`, `ass:nlnondeg` `P.NlNondegAt_53x` and `ass:infoeps`
`P.InfoEps_53x` of `LocalTruth_53x.lean`. The proofs apply the `P1ScoreFamily` results to an extension `Q` of `P`
(`exists_ext_53x`) and transfer back (`rawInfo_ext_53x`, `nlNondegAt_ext_53x`, …): the extension equals `P` at the
truth.

* **`nlboundary_local_53x`** (B1): `I_{n,JJ}`, the efficient information about `θ_J` with `σ_ε²` known
  (`jetInfo_53x`), and with the other jets and `σ_ε²` unknown (`rawInfo_53x`, `P2effInfo` = `inf_{w_J=1}wᵀIw`), divided by
  `log n`, tend to `|D̄|A V_d/(2d(2π)^d)·(d/s)`, where `V_d = d|B₁| = |S^{d−1}|` and `s = 2β`, i.e. the paper's
  `|D|A|S^{d−1}|/(2(2π)^d)·log N_n{1+o(1)}` (`log N_n = log n/(2β)`; `|D̄| = |D|` as `|∂D| = 0`).
* **`nlorders_local_53x`** (O1): (i) `vᵀIₙv ≥ c∑v_a²∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}` on the jet span
  (`JetInfoLower_53x`), and (ii) `ass:infoeps` with all three clauses (`InfoEps_53x`, including `I_{n,εε} ≥ cn`), on
  designs with fill distance `≤ C₀n^{-1/d}` on a set with nonempty interior, locations in a bounded set, repeats
  allowed (`QuasiUnifK2`).
* **`nlnoise_local_53x`** (N1, N2, N4), every design in a bounded `D`, `Kₙ → ∞`:
  (a) `|I_{n,εε}/(n/(2σ⁴)) − 1| ≤ C N_n^d/n`, and `I_{n,εε}/(n/(2σ⁴)) → 1`;
  (b) `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}`;
  (c) if `I_{n,aa} ≥ c∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}`: `|I_{n,aε}|/(I_{n,aa}I_{n,εε})^{1/2} ≤ {C N_n^d/n}^{1/2}` for
  `γ_a ≤ d/2` (the paper's rate for `γ_a < d/2`), and `≤ {C N_n^d/(n log N_n)}^{1/2}` for `γ_a = d/2`.
  The unknown-smoothness parenthetical (N3) is `GaussianLean.Skeleton.P2_nlnoise_beta_53x` (conditional, as in the
  paper).

Bundles (clause → declaration maps in their docstrings): **`prop_nlboundary_paper_53x`**, **`prop_nlorders_paper_53x`**,
**`prop_nlnoise_paper_53x`**.

Non-vacuity: `maternNoisyLocal_nlNondeg_53x`, `maternNoisyLocal_infoEps_53x` (the Matérn family with noise, `noisy_hyps_witness_matern_52v`,
satisfies `NlNondegAt_53x`, and on every prop:nlorders design, e.g. the cube grid, `InfoEps_53x`); `wLocal_nlboundary_53x` (the witness family of `Part2Witness` (`d = 4`,
`γ = 2 = d/2`, `|ω|⁴s² → 1/4`) satisfies the hypotheses of `nlboundary_local_53x`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.NlMass MLEJets.Part1Lower

/-- `|a/(bc)^{1/2}| ≤ M^{1/2}` from `a²/(bc) ≤ M`. -/
lemma abs_corr_le_of_sq_53x {a b c M : ℝ} (h : a ^ 2 / (b * c) ≤ M) : |a / Real.sqrt (b * c)| ≤ Real.sqrt M := by
  rcases le_or_gt (b * c) 0 with hbc | hbc
  · rw [Real.sqrt_eq_zero'.2 hbc, div_zero, abs_zero]; exact Real.sqrt_nonneg _
  · have e : |a / Real.sqrt (b * c)| = Real.sqrt (a ^ 2 / (b * c)) := by
      rw [Real.sqrt_div' _ hbc.le, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hbc)]
    rw [e]
    exact Real.sqrt_le_sqrt h

namespace P1ScoreLocal'

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`prop:nlboundary` for the paper's family** (supp/part2.tex l.120–123): `ass:nlnondeg` at the truth, a coordinate
`J` of order `γ_J = d/2` with `|ω|^d s_J² → A`, the other jet coordinates of order `< d/2`, `D` bounded with
`|D̄| > 0` and `|∂D| = 0`, designs of `n` locations in `D` (not necessarily distinct) satisfying `ass:design`:
`I_{n,JJ}`, the efficient information about `θ_J` with `σ_ε²` known, and with the other jet coordinates and `σ_ε²`
unknown, are all `|D̄|A V_d/(2d(2π)^d)·(d/s)·log n{1+o(1)}` (`V_d = |S^{d−1}|`, `s = 2β`). -/
theorem nlboundary_local_53x {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    ∀ J : Fin q, 2 * P.γ J = d → (∀ a, a ≠ J → 2 * P.γ a < d) → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) →
      volume (frontier D) = 0 →
      ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n, K n = n) →
        (∀ n j, x n j ∈ D) → MLEJets.Part1Lower.AssDesign D x →
        Tendsto (fun n : ℕ => P.rawInfo_53x K x σ0sq n J.castSucc J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.jetInfo_53x K x σ0sq n) J / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.rawInfo_53x K x σ0sq n) J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) := by
  intro J hγJ hγa A hA hlim hfr K x hKn hxD hdes
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have hlim' : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ d * (Dr.extend 1 one_pos).Dℓ (Dr.extend 1 one_pos).θ0 (Dr.extend 1 one_pos).η0 ω
        (Pi.single J 1) ^ 2 - A| ≤ η := by
    intro η hη
    obtain ⟨R, hR⟩ := hlim η hη
    exact ⟨R, fun ω hω => by rw [P.ext_Dell0_53x Dr one_pos]; exact hR ω hω⟩
  have h := (Dr.extend 1 one_pos).part2_a_iii_sharp_51m hσ hd hγd ((P.nlNondegAt_ext_53x Dr one_pos).2 hnd) hD hvol
    J hγJ hγa A hA hlim' hfr K x hKn hxD hdes
  rw [P.rawInfo_ext_53x K x σ0sq Dr one_pos, P.jetInfo_ext_53x K x σ0sq Dr one_pos] at h
  exact h

/-- **`prop:nlorders` for the paper's family** (supp/part2.tex l.114–118): under `ass:nlnondeg` at the truth, on designs
with fill distance `≤ C₀Kₙ^{-1/d}` on some set with nonempty interior (locations in a bounded set, repeats allowed),
`Kₙ → ∞`: (i) `vᵀIₙv ≥ c∑_a v_a²∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}` for all large `n` and all `v` in the jet span; (ii)
`ass:infoeps` holds (all three clauses: jet diagonal, `I_{n,εε} ≥ cKₙ`, smallest eigenvalue of `Γₙ` at least `c`). -/
theorem nlorders_local_53x {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt_53x) {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → E) (hQ : P1ScoreFamily.QuasiUnifK2 D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    P.JetInfoLower_53x K x σ0sq ∧ P.InfoEps_53x K x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have hnd' := (P.nlNondegAt_ext_53x Dr one_pos).2 hnd
  have hIE := NoisyScaleR52v.infoEpsJet_of_nlNondeg_52v (Dr.extend 1 one_pos) K x hσ hd hγd hnd' hD hQ hK
  have hee := (Dr.extend 1 one_pos).rawInfo_ee_tendsto K x σ0sq hσ hD hQ.1 hK
  rw [P.rawInfo_ext_53x K x σ0sq Dr one_pos] at hee
  refine ⟨(P.jetInfoLower_ext_53x K x σ0sq Dr one_pos).1
      ((Dr.extend 1 one_pos).jetInfoLower_of_infoEpsJet hK hγd hIE),
    (P.infoEpsJet_ext_53x K x σ0sq Dr one_pos).1 hIE, 1 / (4 * σ0sq ^ 2), by positivity, ?_⟩
  filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hK.eventually_gt_atTop 0] with n hn hKn
  have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
  rw [lt_div_iff₀ hν] at hn
  have : 1 / (4 * σ0sq ^ 2) * (K n : ℝ) = 1 / 2 * ((K n : ℝ) / (2 * σ0sq ^ 2)) := by field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **`prop:nlnoise` for the paper's family, with the rates** (supp/part2.tex l.100–105; review N1, N2, N4). Known
smoothness, `f₀ ≍ (1+|ω|)^{-s}` (`s = 2β > d`), `|s_a| ≤ Cw_{γ_a}` (`ass:score`(a)); every set of `Kₙ` locations
in a bounded `D`, `Kₙ → ∞`, `N_n = Kₙ^{1/s}`:
(a) `|I_{n,εε}/(Kₙ/(2σ⁴)) − 1| ≤ C N_n^d/Kₙ` eventually, and `I_{n,εε}/(Kₙ/(2σ⁴)) → 1`;
(b) `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` eventually, every jet coordinate `a`;
(c) for a jet coordinate `a` with `I_{n,aa} ≥ c∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}`: the correlation
`|I_{n,aε}|/(I_{n,aa}I_{n,εε})^{1/2}` is at most `{C N_n^d/Kₙ}^{1/2}` (`γ_a ≤ d/2`, the paper's rate for `γ_a < d/2`)
and at most `{C N_n^d/(Kₙ log N_n)}^{1/2}` when `γ_a = d/2`. -/
theorem nlnoise_local_53x {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) - 1| ≤
        C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((K n : ℕ) : ℝ))) ∧
    Tendsto (fun n => P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
      atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin q, ∀ᶠ n in atTop,
      |P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.last q)| ≤
        C * ∫ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 + ‖ω‖) ^ (-P.γ a)) ∧
    (∀ a : Fin q, 2 * P.γ a ≤ d →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c * P.Jε_53x K n a ≤ P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.castSucc a)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        |P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.last q) /
          Real.sqrt (P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) *
            P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q))| ≤
          Real.sqrt (C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((K n : ℕ) : ℝ)))) ∧
    (∀ a : Fin q, 2 * P.γ a = d →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c * P.Jε_53x K n a ≤ P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.castSucc a)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        |P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.last q) /
          Real.sqrt (P.rawInfo_53x K x σ0sq n (Fin.castSucc a) (Fin.castSucc a) *
            P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q))| ≤
          Real.sqrt (C * ((((K n : ℕ) : ℝ) ^ P.s⁻¹) ^ d /
            (((K n : ℕ) : ℝ) * Real.log (((K n : ℕ) : ℝ) ^ P.s⁻¹))))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have hI := P.rawInfo_ext_53x K x σ0sq Dr one_pos
  have hJ := P.Jε_ext_53x K Dr one_pos
  set Q := Dr.extend 1 one_pos
  have h1 := Q.rawInfo_ee_rate_53x K x σ0sq hσ hD hxD hK
  have h2 := Q.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have h3 := Q.rawInfo_cross_int_53x K x σ0sq hσ hD hxD hK
  rw [hI] at h1 h2 h3
  refine ⟨h1, h2, h3, fun a ha hinfo => ?_, fun a ha hinfo => ?_⟩
  · rw [← hI, ← hJ] at hinfo
    obtain ⟨C, hC, hev⟩ := Q.rawInfo_corr_sq_rate_53x K x σ0sq hσ hd hD hxD hK a ha hinfo
    rw [hI] at hev
    exact ⟨C, hC, hev.mono fun n hn => abs_corr_le_of_sq_53x hn⟩
  · rw [← hI, ← hJ] at hinfo
    obtain ⟨C, hC, hev⟩ := Q.rawInfo_corr_sq_rate_half_53x K x σ0sq hσ hd hD hxD hK a ha hinfo
    rw [hI] at hev
    exact ⟨C, hC, hev.mono fun n hn => abs_corr_le_of_sq_53x hn⟩

end P1ScoreLocal'

/-! ### Non-vacuity -/

section NonVac

open NoisyScaleR52v

/-- **The Matérn family with noise satisfies `ass:nlnondeg` at the truth** (as the paper's family). -/
theorem maternNoisyLocal_nlNondeg_53x {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) :
    (maternNoisyLocal_52v s hs hd4).NlNondegAt_53x :=
  maternNoisy_nlNondegAt_52v s hs hd4

/-- **`prop:nlorders` is not vacuous**: for the Matérn family with noise on every prop:nlorders design (in particular
the cube grid, `cube_quasiUnifK2_52v`), its conclusion, `ass:infoeps` with all three clauses, holds. -/
theorem maternNoisyLocal_infoEps_53x {d : ℕ} (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d)
    {σ0sq : ℝ} (hσ : 0 < σ0sq) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hQ : P1ScoreFamily.QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    (maternNoisyLocal_52v s hs hd4).JetInfoLower_53x K x σ0sq ∧ (maternNoisyLocal_52v s hs hd4).InfoEps_53x K x σ0sq :=
  (maternNoisyLocal_52v s hs hd4).nlorders_local_53x hσ hd (fun j => by show 2 * (0 : ℝ) ≤ d; simp)
    (maternNoisyLocal_nlNondeg_53x s hs hd4) hD K x hQ hK

/-- The boundary witness of `Part2Witness` (`d = 4`, one jet coordinate of order `γ = 2 = d/2`, score `v` with
`|ω|⁴v² → 1/4`) as the paper's family (`U = H' = B(0,1)`). -/
def wLocal_53x (r : ℕ) : P1ScoreLocal' 1 (P2Vec r) 4 :=
  (Part2Witness.wFamily r).toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

/-- **`prop:nlboundary` is not vacuous**: the boundary witness satisfies every hypothesis on the family
(`ass:nlnondeg`, `γ_J = d/2` with `|ω|^d s_J² → 1/4`, the orders `≤ d/2`); with `D = B̄(0,1) ⊆ ℝ⁴`
(`|D̄| > 0`, `|∂D| = 0`), its conclusion holds on every `ass:design` design of `n` locations in `D`. -/
theorem wLocal_nlboundary_53x (r : ℕ) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    (wLocal_53x r).NlNondegAt_53x ∧ 2 * (wLocal_53x r).γ 0 = (4 : ℕ) ∧
    (∀ η > 0, ∃ R : ℝ, ∀ ω : EuclideanSpace ℝ (Fin 4), R ≤ ‖ω‖ →
      |‖ω‖ ^ 4 * (wLocal_53x r).Dℓ (wLocal_53x r).θ0 (wLocal_53x r).η0 ω (Pi.single 0 1) ^ 2 - 1 / 4| ≤ η) ∧
    type_of% ((wLocal_53x r).nlboundary_local_53x hσ (by norm_num)
      (fun j => by show (2 : ℝ) * 2 ≤ ((4 : ℕ) : ℝ); norm_num) (Part2Witness.wFamily_nlNondegAt (r := r) 0)
      (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := 1)) Part2Witness.vol_closedBall_pos) := by
  refine ⟨Part2Witness.wFamily_nlNondegAt (r := r) 0, by show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ); norm_num, ?_, ?_⟩
  · intro η hη
    obtain ⟨R, hR⟩ := vB_lim η hη
    exact ⟨R, fun ω hω => by
      show |‖ω‖ ^ 4 * (Part2Witness.wFamily r).Dℓ (Part2Witness.wFamily r).θ0 (Part2Witness.wFamily r).η0 ω
        (Pi.single 0 1) ^ 2 - 1 / 4| ≤ η
      rw [Part2Witness.wFamily_score]; exact hR ω hω⟩
  · exact (wLocal_53x r).nlboundary_local_53x hσ (by norm_num)
      (fun j => by show (2 : ℝ) * 2 ≤ ((4 : ℕ) : ℝ); norm_num) (Part2Witness.wFamily_nlNondegAt (r := r) 0)
      (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := 1)) Part2Witness.vol_closedBall_pos

end NonVac

/-- ** bundle, `prop:nlboundary`** (clause → declaration):
* hypotheses on the paper's family (`P1ScoreLocal'`), `ass:nlnondeg` at the truth (`NlNondegAt_53x`), `γ_J = d/2`,
  `|ω|^d s_J² → A`, other orders `< d/2`, `ass:design`, locations not necessarily distinct →
  `P1ScoreLocal'.nlboundary_local_53x` (I_{n,JJ}, efficient information with `σ_ε²` known, and with the other
  jets and `σ_ε²` unknown, all `κ log n{1+o(1)}`);
* the information is the paper's: `P1ScoreLocal'.rawInfo_53x`, `jetInfo_53x`; transfer from any extension:
  `rawInfo_ext_53x`, `jetInfo_ext_53x`, `nlNondegAt_ext_53x`;
* non-vacuity: `wLocal_nlboundary_53x`. -/
theorem prop_nlboundary_paper_53x :
    (type_of% @P1ScoreLocal'.nlboundary_local_53x) ∧ (type_of% @P1ScoreLocal'.rawInfo_ext_53x) ∧
    (type_of% @P1ScoreLocal'.jetInfo_ext_53x) ∧ (type_of% @P1ScoreLocal'.nlNondegAt_ext_53x) ∧
    (type_of% @wLocal_nlboundary_53x) :=
  ⟨@P1ScoreLocal'.nlboundary_local_53x, @P1ScoreLocal'.rawInfo_ext_53x, @P1ScoreLocal'.jetInfo_ext_53x,
    @P1ScoreLocal'.nlNondegAt_ext_53x, @wLocal_nlboundary_53x⟩

/-- ** bundle, `prop:nlorders`** (clause → declaration):
* (i) `vᵀIₙv ≥ c∑v_a²∫_{|ω|≤N_n}w_{γ_a}²` on the jet span, and (ii) `ass:infoeps` (three clauses), for the paper's family
  on fill-distance designs with repeats → `P1ScoreLocal'.nlorders_local_53x` (`JetInfoLower_53x`, `InfoEps_53x`);
* transfer: `jetInfoLower_ext_53x`, `infoEpsJet_ext_53x`;
* non-vacuity: `maternNoisyLocal_nlNondeg_53x`, `maternNoisyLocal_infoEps_53x` (with `noisy_hyps_witness_matern_52v`,
  `cube_quasiUnifK2_52v`). -/
theorem prop_nlorders_paper_53x :
    (type_of% @P1ScoreLocal'.nlorders_local_53x) ∧ (type_of% @P1ScoreLocal'.jetInfoLower_ext_53x) ∧
    (type_of% @P1ScoreLocal'.infoEpsJet_ext_53x) ∧ (type_of% @maternNoisyLocal_nlNondeg_53x) ∧
    (type_of% @maternNoisyLocal_infoEps_53x) ∧ (type_of% @NoisyScaleR52v.cube_quasiUnifK2_52v) :=
  ⟨@P1ScoreLocal'.nlorders_local_53x, @P1ScoreLocal'.jetInfoLower_ext_53x, @P1ScoreLocal'.infoEpsJet_ext_53x,
    @maternNoisyLocal_nlNondeg_53x, @maternNoisyLocal_infoEps_53x, @NoisyScaleR52v.cube_quasiUnifK2_52v⟩

/-- ** bundle, `prop:nlnoise`** (clause → declaration):
* (a) rate and limit of `I_{n,εε}`, (b) the cross bound with the integral, (c) the correlation rates
  (`γ_a ≤ d/2`: `O{(N^d/n)^{1/2}}`; `γ_a = d/2`: `O[{N^d/(n log N)}^{1/2}]`), for the paper's family, every design in a
  bounded set → `P1ScoreLocal'.nlnoise_local_53x`; family-level pieces `P1ScoreFamily.rawInfo_ee_rate_53x`,
  `rawInfo_cross_int_53x`, `rawInfo_corr_sq_rate_53x`, `rawInfo_corr_sq_rate_half_53x`; the integrals
  `int_ball_wpow_half_le_53x`, `log_le_int_ball_wpow_53x`;
* (d) unknown smoothness, conditional (`∫|s_β|dμ^ε ≤ CN^d log N` ⇒ the rate with an extra `log N`) →
  `GaussianLean.Skeleton.P2_nlnoise_beta_53x`;
* non-vacuity: the hypotheses are those of `P1ScoreLocal'` (e.g. `maternNoisyLocal_52v`), any design in a bounded set
  (e.g. the cube grid); the premise of (c) holds on prop:nlorders designs (`maternNoisyLocal_infoEps_53x`). -/
theorem prop_nlnoise_paper_53x :
    (type_of% @P1ScoreLocal'.nlnoise_local_53x) ∧ (type_of% @P1ScoreFamily.rawInfo_ee_rate_53x) ∧
    (type_of% @P1ScoreFamily.rawInfo_cross_int_53x) ∧ (type_of% @P1ScoreFamily.rawInfo_corr_sq_rate_53x) ∧
    (type_of% @P1ScoreFamily.rawInfo_corr_sq_rate_half_53x) ∧ (type_of% @int_ball_wpow_half_le_53x) ∧
    (type_of% @log_le_int_ball_wpow_53x) ∧ (type_of% @GaussianLean.Skeleton.P2_nlnoise_beta_53x) ∧
    (type_of% @maternNoisyLocal_infoEps_53x) :=
  ⟨@P1ScoreLocal'.nlnoise_local_53x, @P1ScoreFamily.rawInfo_ee_rate_53x, @P1ScoreFamily.rawInfo_cross_int_53x,
    @P1ScoreFamily.rawInfo_corr_sq_rate_53x, @P1ScoreFamily.rawInfo_corr_sq_rate_half_53x,
    @int_ball_wpow_half_le_53x, @log_le_int_ball_wpow_53x, @GaussianLean.Skeleton.P2_nlnoise_beta_53x,
    @maternNoisyLocal_infoEps_53x⟩

end MLEJets.Bridge
