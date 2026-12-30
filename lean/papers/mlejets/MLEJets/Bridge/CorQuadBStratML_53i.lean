import Mathlib
import MLEJets.Bridge.CorQuadStratInfo_53i
import MLEJets.Bridge.P1CorVerifyDPaper

/-!
# `cor:quad`(b) on design (II): `ass:info`, `ass:ident` and maximum likelihood under `cor:verify`(d)

Paper, `cor:quad`(b): "On design (II), under the conditions of Corollary `cor:verify`(d), … maximum likelihood
attains `I^eff_n(θ_j)`"; proof of `prop:quad`(c): "For design (II), Proposition `prop:quorders` (known smoothness,
first part of Assumption `ass:quasi`) gives Assumption `ass:info` … Proposition `prop:quident` and Theorem
`M-thm:main1`(b) give the efficiency of maximum likelihood."

* `exists_ball_interior_53i`: a closed ball in `D°` (`D°` is nonempty when `|D̄| > 0`, `|∂D| = 0`);
* `strat_quasi_53i`: the first part of `ass:quasi` for the stratified designs: on a ball `K₂ ⊂ D°`, the fill
  distance is eventually `≤ C_f n^{-1/d}` (`strat_fill_distance`, `n h^d → |D̄|`), every realization;
* **`ml_efficient_strat_d_53i`**: for every realization of the stratified design along `h_m → 0`, after dropping
  the finitely many `m` with no cell (`n_m ≥ 1` from `m₀` on), the conclusions of the library's `cor_verify_d_paper`
  for the model on these designs: `ass:info`, `ass:ident`, and `thm:main1`(b) (every maximiser selection, nuisance
  fixed or maximised, satisfies `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands and attains the minimax bound).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set
open scoped Topology

namespace MLEJets.StratInfoR53i

open GaussianLean MLEJets.Bridge AsymptoticStats.RandomDesign GaussianLean.Skeleton.LK

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A closed ball inside `D°`. -/
lemma exists_ball_interior_53i {D : Set (EuclideanSpace ℝ (Fin d))}
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) :
    ∃ c : EuclideanSpace ℝ (Fin d), ∃ r > 0, closedBall c r ⊆ interior D := by
  have hcl : closure D ⊆ interior D ∪ frontier D := by
    intro x hx
    by_cases hxi : x ∈ interior D
    · exact Or.inl hxi
    · exact Or.inr ⟨hx, hxi⟩
  have hUpos : volume (interior D) ≠ 0 := by
    intro h0
    have : volume (closure D) = 0 := measure_mono_null hcl (measure_union_null h0 hfr)
    rw [this] at hvol; simp at hvol
  obtain ⟨c, hc⟩ := nonempty_of_measure_ne_zero hUpos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  exact ⟨c, ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

/-- **The first part of `ass:quasi` for the stratified designs**, every realization. -/
theorem strat_quasi_53i (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) {K₂ : Set E}
    (hK₂ : IsCompact K₂) (hK₂D : K₂ ⊆ interior D) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j) :
    ∃ Cf : ℝ, ∀ᶠ m in atTop, ∀ y ∈ K₂, ∃ i, dist (stratDesign_53i D (h m) (T m) i) y ≤
      Cf * (((stratCells_53i D (h m)).ncard : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set V := (volume (closure D)).toReal
  obtain ⟨h₀, hh₀, hfill⟩ := strat_fill_distance hK₂ hK₂D
  have hc := (tendsto_card_mul_53i hDb hfr).comp hh
  have hle : ∀ᶠ m in atTop, ((stratCells_53i D (h m)).ncard : ℝ) * h m ^ d ≤ 2 * V := by
    have := hc.eventually (gt_mem_nhds (by linarith : V < 2 * V))
    exact this.mono fun m hm => hm.le
  have hsmall : ∀ᶠ m in atTop, h m < h₀ := (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds hh₀)
  refine ⟨Real.sqrt d * (2 * V) ^ (1 / (d : ℝ)), ?_⟩
  filter_upwards [hle, hsmall] with m hm hm₀ y hy
  obtain ⟨j, hj, hdist⟩ := hfill (h m) (hhpos m) hm₀ (T m) (hT m) y hy
  have hf := stratCells_finite_53i hDb (hhpos m)
  obtain ⟨k, hk⟩ := (cellEnum_spec_53i hf).2.2 j hj
  refine ⟨k, ?_⟩
  have e : stratDesign_53i D (h m) (T m) k = T m j := by simp only [stratDesign_53i, hk]
  rw [e, dist_comm]
  refine hdist.trans ?_
  set n : ℝ := ((stratCells_53i D (h m)).ncard : ℝ)
  have hhm := hhpos m
  by_cases hn0 : n = 0
  · exfalso
    have : j ∈ stratCells_53i D (h m) := hj
    have hne : (stratCells_53i D (h m)).Nonempty := ⟨j, this⟩
    have := (Set.ncard_pos hf).2 hne
    simp only [n] at hn0
    exact_mod_cast (Nat.pos_iff_ne_zero.1 this) (by exact_mod_cast hn0)
  have hnpos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn0)
  have hhd : h m ^ d ≤ 2 * V / n := by rw [le_div_iff₀ hnpos]; linarith
  have h1 : h m = (h m ^ d) ^ (1 / (d : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hhm.le, mul_one_div_cancel hdR.ne', rpow_one]
  have h2 : (h m ^ d) ^ (1 / (d : ℝ)) ≤ (2 * V / n) ^ (1 / (d : ℝ)) :=
    rpow_le_rpow (by positivity) hhd (by positivity)
  have h3 : (2 * V / n) ^ (1 / (d : ℝ)) = (2 * V) ^ (1 / (d : ℝ)) * n ^ (-(1 / (d : ℝ))) := by
    rw [div_rpow (by positivity) hnpos.le, rpow_neg hnpos.le, div_eq_mul_inv]
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  calc Real.sqrt d * h m ≤ Real.sqrt d * ((2 * V) ^ (1 / (d : ℝ)) * n ^ (-(1 / (d : ℝ)))) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left (h1 ▸ h2) hsd
    _ = _ := by ring

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 4000000 in
/-- **Design (II), `cor:verify`(d) case: `ass:info`, `ass:ident` and maximum likelihood, every realization.** -/
theorem ml_efficient_strat_d_53i (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hC2 : P.ScoreC2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun _ =>
      stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
    let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have hd0 : 0 < d := hd

  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd0 hDb hfr hvol hh
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hn.eventually_ge_atTop 1)
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hKt : Tendsto (fun m => (stratCells_53i D (h (m + m₀))).ncard) atTop atTop :=
    hn.comp (tendsto_add_atTop_nat m₀)
  obtain ⟨c, r, hr, hball⟩ := exists_ball_interior_53i hfr hvol
  obtain ⟨Cf, hCf⟩ := strat_quasi_53i hd0 hDb hfr hvol (isCompact_closedBall c r) hball hh'
    (fun _ => hhpos _) (fun m => T (m + m₀)) (fun _ => hT _)
  have hK₂ : (interior (closedBall c r)).Nonempty :=
    ⟨c, interior_mono ball_subset_closedBall (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩
  refine ⟨m₀, fun m => hm₀ _ (Nat.le_add_left _ _), ?_⟩
  intro Pe K x hx M
  obtain ⟨hinfo, hid, hml, -⟩ := P.cor_verify_d_paper hR hΘc hΘcv hΘU hΘ hd hC2 (K := K) (x := x) hx
    (fun m => hm₀ _ (Nat.le_add_left _ _)) hKt hDb
    (fun m k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k) hK₂ hCf hγd hdiff hgrad
    hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs
  exact ⟨hinfo, hid, hml⟩

end MLEJets.StratInfoR53i
