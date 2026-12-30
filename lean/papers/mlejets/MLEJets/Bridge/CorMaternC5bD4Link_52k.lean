import MLEJets.Bridge.CorMaternC5bD4Model_52k
import MLEJets.Bridge.CorMaternD4Unknown_51q

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown, 5(b) pilot: the link `(μ₀ᶜ, μ₁, β) ↦ (τᶜ, a, β)`

Gap R3, piece (iii): `LinkOK5b` for the link `gₙ(x) = (log x₀, a_r - x₁/(x₂x₀), x₂)` from the companion coordinates
`(μ̂ᶜ₀, μ̂₁, β̂)` of the `J = 1` basis to the centred `(τᶜ, a, β)` jet (`a₀ = a_r - μ₁/(β₀μ₀)`,
`range_eq_muD4_52k`).

* **`aE_diag_lower_J1_52k`**, `aE_diag_lower_J1_ev_52k`: the companion information diagonal for `J = 1` with
  `γ₀ = 0`, `γ₁ = d/2`: `D^e_{00}, D^e_{ββ} ≥ c h^{-d}` (5(a)'s interior Gram rate, 5(b)(2) `thm5b'_diag`) and
  `D^e_{11} ≥ c log(1/h)` (5(a)'s boundary rate `diag_rate_boundary`).
* **`linkOK5b_linkD4_52k`** (abstract): `LinkOK5b` for this link from two rates `rₙ ≤ sₙ → 0`, `Δ_τ, Δ_β ≥ c rₙ`,
  `Δ_a ≥ c sₙ`, `√D^e_{00} rₙ, √D^e_{11} sₙ, √D^e_{ββ} rₙ ≥ c` (the `a`-coordinate through a local Lipschitz bound
  of `x ↦ x₁/(x₂x₀)`, `ContDiffAt.exists_lipschitzOnWith`).
* **`centDelta_matL_d4_ge_52k`**: for the Matérn `(τ, a, β)` jet in `d = 4`, `Δ_τ, Δ_β ≥ (Ch^{-4})^{-1/2}`
  (the `(τ, β)` block is that of the `(τ, β)` jet at range `a₀`, `centDelta_nL_ge`) and
  `Δ_a ≥ (C log(1/h))^{-1/2}` (`gammaS_b_d4_full`'s sharp `J_{h,aa}` asymptotics).
* **`linkOK5b_matern_d4_52k`**: the link condition for the concrete `d = 4` instance.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5bD4R52k

/-! ### The companion information for `J = 1`, `γ = (0, d/2)` -/

section info

variable {d : ℕ} {D : GridDesign d 1} {bβ eβ ℓ : ℝ → Fin (1 + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (1 + 1) → ℝ} {β : ℝ} {γ : Fin (1 + 1) → ℝ} {γR lo hi : ℝ}

/-- **`D^e_{00}, D^e_{ββ} ≥ c h^{-d}` and `D^e_{11} ≥ c log(1/h)`** (`J = 1`, `γ₁ = d/2`). -/
theorem aE_diag_lower_J1_52k (R : C5b.RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    (hγ1 : γ 1 = d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) 0 ∧
      c * Real.log (1 / D.h N) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) 1 ∧
      c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.last _) := by
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hγ0 : γ 0 = 0 := Mo.gamma_zero
  obtain ⟨c0, hc0, h0⟩ := Mo.diag_rate_interior 0 (by rw [hγ0]; linarith)
  obtain ⟨c1, hc1, h1⟩ := Mo.diag_rate_boundary 1 hγ1
  set I : ℝ := ∫ u in Metric.closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - C5b.Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h := C5b.integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => C5b.PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - C5b.Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold C5b.PhiB; ring
    have h' : 0 < ∫ u in Metric.closedBall (0 : Freq d) (D.c * π), C5b.PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 := h
    rw [e] at h'; exact h'
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  set κ : ℝ := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  have hden : ∀ N, μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I = κ * D.h N ^ (-(d : ℝ)) := by
    intro N
    rw [Real.rpow_neg (hh N).le, Real.rpow_natCast, div_mul_eq_div_div, div_pow]
    simp only [κ]; field_simp
  have hDlow : ∀ᶠ N in atTop, κ / 2 * D.h N ^ (-(d : ℝ)) ≤
      gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.last _) := by
    filter_upwards [(C5b.thm5b'_diag R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with N hN
    rw [hden N] at hN
    have hpos : 0 < κ * D.h N ^ (-(d : ℝ)) := mul_pos hκ (Real.rpow_pos_of_pos (hh N) _)
    rw [lt_div_iff₀ hpos] at hN
    linarith
  refine ⟨min (min c0 c1) (κ / 2), lt_min (lt_min hc0 hc1) (by positivity), ?_⟩
  filter_upwards [h0, h1, hDlow] with N hN0 hN1 hNb
  have hp : 0 ≤ D.h N ^ (-(d : ℝ)) := (Real.rpow_pos_of_pos (hh N) _).le
  refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans hNb⟩
  · have e := C5b.gramDiag_aE_castSucc D bβ μ β N 0
    have e2 : (C5b.withBasis D (bβ β)).h N ^ (2 * γ 0 - d) = D.h N ^ (-(d : ℝ)) := by
      rw [hγ0]; congr 1; ring
    rw [e2] at hN0
    show _ ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.castSucc 0)
    rw [e]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hp).trans hN0
  · have e := C5b.gramDiag_aE_castSucc D bβ μ β N 1
    show _ ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.castSucc 1)
    rw [e]
    by_cases hl : 0 ≤ Real.log (1 / D.h N)
    · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hl).trans hN1
    · push Not at hl
      have : 0 ≤ gramDiag ((C5b.withBasis D (bβ β)).K N) ((C5b.withBasis D (bβ β)).a N) 1 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm : 0 < min (min c0 c1) (κ / 2) := lt_min (lt_min hc0 hc1) (by positivity)
      nlinarith

/-- `aE_diag_lower_J1_52k` under `GridModelPaperEv` (tail designs). -/
theorem aE_diag_lower_J1_ev_52k (R : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    (hγ1 : γ 1 = d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) 0 ∧
      c * Real.log (1 / D.h N) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) 1 ∧
      c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.last _) := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  obtain ⟨c, hc, H⟩ := aE_diag_lower_J1_52k (D := D.shift N₀) R Ms' A hγ1
  refine ⟨c, hc, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 H
  refine eventually_atTop.2 ⟨a + N₀, fun b hb => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + N₀ := ⟨b - N₀, by omega⟩
  exact ha k (by omega)

end info

/-! ### The link and its abstract rate condition -/

/-- The `(τ, a, β)` link: `gₙ(x) = (log x₀, a_r - x₁/(x₂x₀), x₂)`. -/
def linkD4_52k (ar : ℝ) (x : Fin (1 + 2) → ℝ) : P3Vec (1 + 2) :=
  ofJet ((Real.log (x 0), fun _ => ar - x 1 / (x 2 * x 0), x 2) : Jet 1)

lemma ofJet_one_apply0 (x : Jet 1) : (ofJet x).ofLp 0 = x.1 := by simp [ofJet]

lemma ofJet_one_apply1 (x : Jet 1) : (ofJet x).ofLp 1 = x.2.1 0 := by simp [ofJet]

lemma ofJet_one_apply2 (x : Jet 1) : (ofJet x).ofLp 2 = x.2.2 := by simp [ofJet]; rfl

lemma snoc_one_apply0 (μ : Fin (1 + 1) → ℝ) (β : ℝ) : C5b.snoc μ β 0 = μ 0 := by simp [C5b.snoc]

lemma snoc_one_apply1 (μ : Fin (1 + 1) → ℝ) (β : ℝ) : C5b.snoc μ β 1 = μ 1 := by simp [C5b.snoc]; rfl

lemma snoc_one_apply2 (μ : Fin (1 + 1) → ℝ) (β : ℝ) : C5b.snoc μ β 2 = β := by simp [C5b.snoc]; rfl

/-- **`LinkOK5b` for the `(τ, a, β)` link from two rates** `rₙ ≤ sₙ → 0`. -/
theorem linkOK5b_linkD4_52k {Δ Dg : ℕ → Fin (1 + 2) → ℝ} {μ : Fin (1 + 1) → ℝ} {τ₀ a₀ β₀ ar : ℝ}
    (hμ : 0 < μ 0) (hβ : 0 < β₀) (hτ : τ₀ = Real.log (μ 0)) (ha : a₀ = ar - μ 1 / (β₀ * μ 0))
    (r s : ℕ → ℝ) (hs0 : Tendsto s atTop (𝓝 0)) {cΔ cD : ℝ} (hcΔ : 0 < cΔ) (hcD : 0 < cD)
    (hrs : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ s n)
    (hΔ : ∀ᶠ n in atTop, cΔ * r n ≤ Δ n 0 ∧ cΔ * s n ≤ Δ n 1 ∧ cΔ * r n ≤ Δ n 2)
    (hD : ∀ᶠ n in atTop, cD ≤ Real.sqrt (Dg n 0) * r n ∧ cD ≤ Real.sqrt (Dg n 1) * s n ∧
      cD ≤ Real.sqrt (Dg n 2) * r n) :
    LinkOK5b Δ (ofJet (matX0 τ₀ a₀ β₀)) Dg (C5b.snoc μ β₀) (fun _ => linkD4_52k ar) := by
  set rt : ℕ → Fin (1 + 2) → ℝ := fun n => ![r n, s n, r n]
  refine linkOK5b_of_rates rt hcD ((hrs.and hD).mono fun n ⟨⟨hr, hrs'⟩, h0, h1, h2⟩ j => ?_) ?_
  · fin_cases j
    · exact ⟨hr, h0⟩
    · exact ⟨hr.trans hrs', h1⟩
    · exact ⟨hr, h2⟩
  intro K
  set θ0 : Fin (1 + 2) → ℝ := C5b.snoc μ β₀
  -- the local Lipschitz bound of `F x = x₁/(x₂x₀)` at `θ₀`
  set F : (Fin (1 + 2) → ℝ) → ℝ := fun x => x 1 / (x 2 * x 0)
  have hθ0 : θ0 0 = μ 0 := snoc_one_apply0 μ β₀
  have hθ1 : θ0 1 = μ 1 := snoc_one_apply1 μ β₀
  have hθ2 : θ0 2 = β₀ := snoc_one_apply2 μ β₀
  have hFd : ContDiffAt ℝ 1 F θ0 := by
    have hne : θ0 2 * θ0 0 ≠ 0 := by rw [hθ0, hθ2]; positivity
    have c1 : ContDiff ℝ 1 (fun x : Fin (1 + 2) → ℝ => x 1) := by fun_prop
    have c2 : ContDiff ℝ 1 (fun x : Fin (1 + 2) → ℝ => x 2 * x 0) := by
      fun_prop
    exact c1.contDiffAt.div c2.contDiffAt hne
  obtain ⟨KL, t, ht, hLip⟩ := hFd.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  set A := |K|
  have hA : 0 ≤ A := abs_nonneg K
  set M0 := 2 / μ 0 * A
  have hM0 : 0 ≤ M0 := by positivity
  set M1 := (KL : ℝ) * A
  have hM1 : 0 ≤ M1 := by positivity
  refine ⟨M0 / cΔ + M1 / cΔ + A / cΔ, ?_⟩
  have hsmall : ∀ᶠ n in atTop, A * s n ≤ μ 0 / 2 ∧ A * s n < ε := by
    have h1 : Tendsto (fun n => A * s n) atTop (𝓝 0) := by simpa using hs0.const_mul A
    exact (h1.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < μ 0 / 2))).and
      (h1.eventually (gt_mem_nhds hε))
  filter_upwards [hrs, hΔ, hsmall] with n ⟨hr, hrs'⟩ ⟨hΔ0, hΔ1, hΔ2⟩ ⟨hs1, hs2⟩ x hx
  have hs : 0 ≤ s n := hr.trans hrs'
  have hx0 : |x 0 - μ 0| ≤ A * r n := by
    have := hx 0; rw [hθ0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hr)
  have hx1 : |x 1 - μ 1| ≤ A * s n := by
    have := hx 1; rw [hθ1] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hs)
  have hx2 : |x 2 - β₀| ≤ A * r n := by
    have := hx 2; rw [hθ2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hr)
  have hArs : A * r n ≤ A * s n := mul_le_mul_of_nonneg_left hrs' hA
  -- `τ`
  have e0 : |(linkD4_52k ar x).ofLp 0 - (ofJet (matX0 τ₀ a₀ β₀)).ofLp 0| ≤ M0 * r n := by
    rw [linkD4_52k, ofJet_one_apply0, ofJet_one_apply0]
    simp only [matX0]
    rw [hτ]
    have := abs_log_sub_log_le hμ (hx0.trans (hArs.trans hs1))
    calc _ ≤ 2 / μ 0 * |x 0 - μ 0| := this
      _ ≤ 2 / μ 0 * (A * r n) := mul_le_mul_of_nonneg_left hx0 (by positivity)
      _ = M0 * r n := by simp only [M0]; ring
  -- `a`
  have hxt : x ∈ t := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    fin_cases j
    · exact lt_of_le_of_lt (by simpa [hθ0] using hx0.trans hArs) hs2
    · exact lt_of_le_of_lt (by simpa [hθ1] using hx1) hs2
    · exact lt_of_le_of_lt (by simpa [hθ2] using hx2.trans hArs) hs2
  have hθt : θ0 ∈ t := mem_of_mem_nhds ht
  have hdist : dist x θ0 ≤ A * s n := by
    refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
    rw [Real.dist_eq]
    fin_cases j
    · simpa [hθ0] using hx0.trans hArs
    · simpa [hθ1] using hx1
    · simpa [hθ2] using hx2.trans hArs
  have e1 : |(linkD4_52k ar x).ofLp 1 - (ofJet (matX0 τ₀ a₀ β₀)).ofLp 1| ≤ M1 * s n := by
    rw [linkD4_52k, ofJet_one_apply1, ofJet_one_apply1]
    simp only [matX0]
    rw [ha]
    have hL := hLip.dist_le_mul x hxt θ0 hθt
    rw [Real.dist_eq] at hL
    have eF : F θ0 = μ 1 / (β₀ * μ 0) := by simp only [F, hθ0, hθ1, hθ2]
    have : ar - x 1 / (x 2 * x 0) - (ar - μ 1 / (β₀ * μ 0)) = -(F x - F θ0) := by
      rw [eF]; simp only [F]; ring
    rw [this, abs_neg]
    refine hL.trans ?_
    calc (KL : ℝ) * dist x θ0 ≤ KL * (A * s n) := mul_le_mul_of_nonneg_left hdist KL.2
      _ = M1 * s n := by simp only [M1]; ring
  -- `β`
  have e2 : |(linkD4_52k ar x).ofLp 2 - (ofJet (matX0 τ₀ a₀ β₀)).ofLp 2| ≤ A * r n := by
    rw [linkD4_52k, ofJet_one_apply2, ofJet_one_apply2]
    simp only [matX0]
    exact hx2
  refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans ?_
  rw [Fin.sum_univ_three]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [scaledV_apply]; exact abs_inv_mul_le_of_rate hcΔ hr hM0 hΔ0 e0
  · rw [scaledV_apply]; exact abs_inv_mul_le_of_rate hcΔ hs hM1 hΔ1 e1
  · rw [scaledV_apply]; exact abs_inv_mul_le_of_rate hcΔ hr hA hΔ2 e2

end MaternC5bD4R52k

end MLEJets.Bridge
