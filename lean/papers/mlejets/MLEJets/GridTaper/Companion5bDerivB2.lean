import MLEJets.GridTaper.Companion5bDBetaRate
/-!
# Companion Theorem 5(b): higher `β`-derivatives of `B^h_j` under the integral (input to HS, step (d))

(supplement `app:unknownbeta`, Proposition `onestep`, step (d): "For the `β`-coordinate the regressor already contains
`∂_βB_j`, so `Φ''_k` involves `∂³_βB_j`; this is why Assumption 4 asks for three `β`-derivatives".)

The mean-value inputs of `hsGramDet_unif_of_deriv` need `β' ↦ ∂_βB^h_j(k;β')` to be differentiable, i.e. the second
`β`-derivative of `B^h_j`. Here, for every order `r ≤ 2`:

* `one_add_log_pow_le`: `(1 + log x)^r ≤ (1 + r/η)^r x^η` for `x ≥ 1`, `η > 0`;
* **`AssD.iterDeriv_dom`**: an integrable dominating bound for `ω ↦ ∂^r_β b_j(ω; β')`, uniform for `β'` in a ball
  around `β₀` (`r ≤ 3`, `d < 2β₀`);
* `AssD.iterDeriv_hasDerivAt`: `β' ↦ ∂^r_β b_j(ω;β')` has derivative `∂^{r+1}_β b_j(ω;β')` on `𝓑` (`r ≤ 2`);
* **`AssD.hasDerivAt_gridB_iter`**: `∂_β B^h(k; ∂^r_β b_j(·;β)) = B^h(k; ∂^{r+1}_β b_j(·;β))` at `β₀`, given the
  measurability of the symbols involved.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- `(1 + log x)^r ≤ (1 + r/η)^r x^η` for `x ≥ 1`, `η > 0`. -/
lemma one_add_log_pow_le {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) (r : ℕ) :
    (1 + Real.log x) ^ r ≤ (1 + r / η) ^ r * x ^ η := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using Real.one_le_rpow hx hη.le
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hε : 0 < η / r := div_pos hη hr'
  have h1 := one_add_log_le_rpow hx hε
  have hlog0 : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg hx; linarith
  have e1 : 1 / (η / r) = r / η := by field_simp
  rw [e1] at h1
  have h2 := pow_le_pow_left₀ hlog0 h1 r
  have hx0 : 0 ≤ x := by linarith
  have e2 : (x ^ (η / r)) ^ r = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; congr 1; field_simp
  rw [mul_pow, e2] at h2
  exact h2

variable {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Integrable domination of `∂^r_β b_j`**, uniformly for `β'` near `β₀` (`r ≤ 3`, `d < 2β₀`, `γ ≥ 0`). -/
theorem AssD.iterDeriv_dom (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (r : ℕ) (hr : r ≤ 3) (j : Fin (J + 1)) :
    ∃ ε > 0, ball β₀ ε ⊆ Set.Ioo lo hi ∧ ∃ bound : Freq d → ℝ, Integrable bound ∧
      ∀ ω, ∀ β' ∈ ball β₀ ε, |iteratedDeriv r (fun b => bβ b j ω) β'| ≤ bound ω := by
  obtain ⟨hlo, hhi⟩ := hβ₀
  set ε := min (min (β₀ - lo) (hi - β₀) / 2) ((2 * β₀ - d) / 8)
  have hε : 0 < ε := lt_min (by have := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi); positivity) (by linarith)
  have hε1 : ε ≤ min (β₀ - lo) (hi - β₀) / 2 := min_le_left _ _
  have hε2 : ε ≤ (2 * β₀ - d) / 8 := min_le_right _ _
  have hm1 := min_le_left (β₀ - lo) (hi - β₀)
  have hm2 := min_le_right (β₀ - lo) (hi - β₀)
  set K := closedBall β₀ ε
  have hKsub : K ⊆ Set.Ioo lo hi := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hballK : ball β₀ ε ⊆ K := ball_subset_closedBall
  obtain ⟨C₁, hC₁⟩ := A.deriv_bdd K hKsub (isCompact_closedBall _ _)
  obtain ⟨C₂, hC₂⟩ := A.deriv_symbol K hKsub (isCompact_closedBall _ _)
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ β₀ (mem_closedBall_self hε.le) 1 (by norm_num) j 0; exact (abs_nonneg _).trans this
  set C₂' := max C₂ 0
  set t₀ := 2 * (β₀ - ε)
  set η := (2 * β₀ - d) / 4
  have hη : 0 < η := by simp only [η]; linarith
  have hdt : (d : ℝ) < t₀ - η := by simp only [t₀, η]; linarith
  have ht₀ : 0 < t₀ - η := lt_of_le_of_lt (Nat.cast_nonneg d) hdt
  set cr : ℝ := (1 + r / η) ^ r
  have hcr : 0 ≤ cr := by positivity
  set bound : Freq d → ℝ := fun ω => (C₁ + C₂' * cr) * (2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))
  refine ⟨ε, hε, hballK.trans hKsub, bound, (integrable_bracket hdt).const_mul _, fun ω β' hβ' => ?_⟩
  have hβ'K := hballK hβ'
  have hβ'lo : β₀ - ε ≤ β' := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ'; linarith [hβ'.1]
  have h2t : 0 ≤ (2:ℝ) ^ t₀ := by positivity
  have hbr0 : 0 ≤ (1 + ‖ω‖) ^ (-(t₀ - η)) := by positivity
  have hcoef : 0 ≤ C₂' * cr := by positivity
  by_cases hω : 1 ≤ ‖ω‖
  · have h := hC₂ β' hβ'K r hr 0 (by norm_num) j ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simp only [Nat.cast_zero, sub_zero] at h
    have hlog : (1 + Real.log ‖ω‖) ^ r ≤ cr * ‖ω‖ ^ η := one_add_log_pow_le hω hη r
    have hpow : ‖ω‖ ^ (-(2 * β' + γ j)) ≤ ‖ω‖ ^ (-t₀) :=
      Real.rpow_le_rpow_of_exponent_le hω (by simp only [t₀]; linarith [hγ j])
    have hmul : ‖ω‖ ^ (-t₀) * ‖ω‖ ^ η = ‖ω‖ ^ (-(t₀ - η)) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    have hbr : ‖ω‖ ^ (-(t₀ - η)) ≤ (2:ℝ) ^ (t₀ - η) * (1 + ‖ω‖) ^ (-(t₀ - η)) :=
      GridModelPaper.rpow_le_two_rpow_bracket hω ht₀.le
    have h2le : (2:ℝ) ^ (t₀ - η) ≤ (2:ℝ) ^ t₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlog0 : 0 ≤ (1 + Real.log ‖ω‖) ^ r := by
      have := Real.log_nonneg hω; positivity
    calc |iteratedDeriv r (fun b => bβ b j ω) β'| ≤ C₂ * ‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖) ^ r := h
      _ ≤ C₂' * ‖ω‖ ^ (-t₀) * (cr * ‖ω‖ ^ η) := by
          calc C₂ * ‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖) ^ r
              = C₂ * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖) ^ r) := by ring
            _ ≤ C₂' * (‖ω‖ ^ (-(2 * β' + γ j)) * (1 + Real.log ‖ω‖) ^ r) :=
                mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
                  (mul_nonneg (Real.rpow_nonneg (norm_nonneg ω) _) hlog0)
            _ ≤ C₂' * (‖ω‖ ^ (-t₀) * (cr * ‖ω‖ ^ η)) := by gcongr
            _ = _ := by ring
      _ = C₂' * cr * ‖ω‖ ^ (-(t₀ - η)) := by rw [← hmul]; ring
      _ ≤ C₂' * cr * ((2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))) :=
          mul_le_mul_of_nonneg_left (hbr.trans (mul_le_mul_of_nonneg_right h2le hbr0)) hcoef
      _ ≤ bound ω := by simp only [bound]; nlinarith [mul_nonneg h2t hbr0]
  · push Not at hω
    have h := hC₁ β' hβ'K r hr j ω
    have hbig : 1 ≤ (2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η)) := by
      have h1 : (2:ℝ) ^ (-(t₀ - η)) ≤ (1 + ‖ω‖) ^ (-(t₀ - η)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : 1 ≤ (2:ℝ) ^ t₀ * (2:ℝ) ^ (-(t₀ - η)) := by
        rw [← Real.rpow_add (by norm_num)]; exact Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith
    calc |iteratedDeriv r (fun b => bβ b j ω) β'| ≤ C₁ := h
      _ ≤ C₁ * ((2:ℝ) ^ t₀ * (1 + ‖ω‖) ^ (-(t₀ - η))) := le_mul_of_one_le_right hC₁0 hbig
      _ ≤ bound ω := by simp only [bound]; nlinarith [mul_nonneg h2t hbr0]

/-- `β' ↦ ∂^r_β b_j(ω; β')` has derivative `∂^{r+1}_β b_j(ω; β')` on `𝓑` (`r ≤ 2`, from `b_j ∈ C³` in `β`). -/
theorem AssD.iterDeriv_hasDerivAt (A : AssD bβ eβ ℓ lo hi β γ γR) (r : ℕ) (hr : r ≤ 2) (j : Fin (J + 1))
    (ω : Freq d) {β' : ℝ} (hβ' : β' ∈ Set.Ioo lo hi) :
    HasDerivAt (fun b => iteratedDeriv r (fun β'' => bβ β'' j ω) b)
      (iteratedDeriv (r + 1) (fun β'' => bβ β'' j ω) β') β' := by
  set g := fun β'' => bβ β'' j ω
  have hC : ContDiffOn ℝ 3 g (Set.Ioo lo hi) := A.smooth_beta j ω
  have hU : UniqueDiffOn ℝ (Set.Ioo lo hi) := uniqueDiffOn_Ioo lo hi
  have hdW : DifferentiableOn ℝ (iteratedDerivWithin r g (Set.Ioo lo hi)) (Set.Ioo lo hi) :=
    hC.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hU
  have heq : ∀ y ∈ Set.Ioo lo hi, iteratedDerivWithin r g (Set.Ioo lo hi) y = iteratedDeriv r g y :=
    fun y hy => iteratedDerivWithin_eq_iteratedDeriv hU
      ((hC.contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le (by norm_cast; omega)) hy
  have hd : DifferentiableOn ℝ (iteratedDeriv r g) (Set.Ioo lo hi) := hdW.congr fun y hy => (heq y hy).symm
  have hda : DifferentiableAt ℝ (iteratedDeriv r g) β' := hd.differentiableAt (isOpen_Ioo.mem_nhds hβ')
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

/-- **`∂_β B^h(k; ∂^r_β b_j(·;β))|_{β₀} = B^h(k; ∂^{r+1}_β b_j(·;β₀))`** (`r ≤ 2`, `d < 2β₀`, `γ ≥ 0`), given the
measurability of `∂^r_β b_j(·;β')` near `β₀` and of `∂^{r+1}_β b_j(·;β₀)`, and integrability at `β₀`. -/
theorem AssD.hasDerivAt_gridB_iter (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (r : ℕ) (hr : r ≤ 2) (j : Fin (J + 1))
    (hm : ∀ β' ∈ Set.Ioo lo hi, AEStronglyMeasurable fun ω => iteratedDeriv r (fun b => bβ b j ω) β')
    (hm' : AEStronglyMeasurable fun ω => iteratedDeriv (r + 1) (fun b => bβ b j ω) β₀)
    (hint : Integrable fun ω => iteratedDeriv r (fun b => bβ b j ω) β₀)
    (D : GridDesign d J) (N : ℕ) (m : Fin d → ℤ) :
    HasDerivAt (fun β' => gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) β') D.χ (D.h N) (D.t N)
        (freqPt D.L m))
      (gridB (fun ω => iteratedDeriv (r + 1) (fun b => bβ b j ω) β₀) D.χ (D.h N) (D.t N) (freqPt D.L m)) β₀ := by
  obtain ⟨ε, hε, hball, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hβ₀ hd2 (r + 1) (by omega) j
  exact hasDerivAt_gridB (F := fun β' ω => iteratedDeriv r (fun b => bβ b j ω) β')
    (F' := fun β' ω => iteratedDeriv (r + 1) (fun b => bβ b j ω) β') hε hbi
    (fun β' hβ' => hm β' (hball hβ')) hint hm' hb
    (fun ω β' hβ' => A.iterDeriv_hasDerivAt r hr j ω (hball hβ')) D.χ (D.h N) (D.t N) (freqPt D.L m)

/-- `ω ↦ ∂^r_β b_j(ω; β')` is measurable for `β' ∈ 𝓑`, `r ≤ 3`. -/
theorem AssD.iterDeriv_measurable (A : AssD bβ eβ ℓ lo hi β γ γR) (j : Fin (J + 1)) :
    ∀ r ≤ 3, ∀ β' ∈ Set.Ioo lo hi, Measurable fun ω => iteratedDeriv r (fun b => bβ b j ω) β' := by
  intro r
  induction r with
  | zero =>
    intro _ β' hβ'
    simpa [iteratedDeriv_zero] using (A.assC β' hβ').meas j
  | succ r ih =>
    intro hr β' hβ'
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo β' hβ'
    have hmeas := measurable_deriv_param (F := fun b ω => iteratedDeriv r (fun b => bβ b j ω) b) hδ
      (fun b hb => ih (by omega) b (hball hb))
      (fun ω => (A.iterDeriv_hasDerivAt r (by omega) j ω hβ').differentiableAt)
    have e : (fun ω => iteratedDeriv (r + 1) (fun b => bβ b j ω) β') =
        fun ω => deriv (fun b => iteratedDeriv r (fun b => bβ b j ω) b) β' := by
      funext ω; rw [iteratedDeriv_succ]
    rw [e]; exact hmeas

/-- **`∂_β B^h(k; ∂^r_β b_j(·;β))|_{β₀} = B^h(k; ∂^{r+1}_β b_j(·;β₀))`** (`r ≤ 2`, `β₀ ∈ 𝓑`, `d < 2β₀`, `γ ≥ 0`),
with all measurability and integrability side conditions discharged. -/
theorem AssD.hasDerivAt_gridB_iter' (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (r : ℕ) (hr : r ≤ 2) (j : Fin (J + 1))
    (D : GridDesign d J) (N : ℕ) (m : Fin d → ℤ) :
    HasDerivAt (fun β' => gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) β') D.χ (D.h N) (D.t N)
        (freqPt D.L m))
      (gridB (fun ω => iteratedDeriv (r + 1) (fun b => bβ b j ω) β₀) D.χ (D.h N) (D.t N) (freqPt D.L m)) β₀ := by
  obtain ⟨ε, hε, hball, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hβ₀ hd2 r (by omega) j
  have hint : Integrable fun ω => iteratedDeriv r (fun b => bβ b j ω) β₀ :=
    hbi.mono' (A.iterDeriv_measurable j r (by omega) β₀ hβ₀).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω β₀ (mem_ball_self hε))
  exact A.hasDerivAt_gridB_iter hγ hβ₀ hd2 r hr j
    (fun β' hβ' => (A.iterDeriv_measurable j r (by omega) β' hβ').aestronglyMeasurable)
    (A.iterDeriv_measurable j (r + 1) (by omega) β₀ hβ₀).aestronglyMeasurable hint D N m

/-- **`β' ↦ ∂_βB^h_j(k;β')` is differentiable**, with derivative `B^h(k; ∂²_β b_j(·;β₀))` at `β₀ ∈ 𝓑`, `d < 2β₀`
(the second `β`-derivative of `B^h_j`). -/
theorem AssD.hasDerivAt_dBh (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (j : Fin (J + 1))
    (D : GridDesign d J) (N : ℕ) (m : Fin d → ℤ) :
    HasDerivAt (fun β' => dBh D bβ N β' j m)
      (gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) β₀) D.χ (D.h N) (D.t N) (freqPt D.L m)) β₀ := by
  have h := A.hasDerivAt_gridB_iter' hγ hβ₀ hd2 1 (by norm_num) j D N m
  have hopen : ∀ᶠ β' in 𝓝 β₀, β' ∈ Set.Ioo lo hi ∧ (d : ℝ) < 2 * β' := by
    have h1 : ∀ᶠ β' in 𝓝 β₀, β' ∈ Set.Ioo lo hi := isOpen_Ioo.mem_nhds hβ₀
    have h2 : ∀ᶠ β' in 𝓝 β₀, (d : ℝ) / 2 < β' := lt_mem_nhds (by linarith)
    filter_upwards [h1, h2] with β' hb1 hb2
    exact ⟨hb1, by linarith⟩
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hopen] with β' ⟨hb1, hb2⟩
  obtain ⟨ε, hε, hball, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hb1 hb2 0 (by norm_num) j
  have hint : Integrable (bβ β' j) :=
    hbi.mono' ((A.assC β' hb1).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω β' (mem_ball_self hε))
  rw [A.dBh_eq hγ hb1 hb2 j hint D N m]
  simp only [iteratedDeriv_one]

/-- **`β' ↦ B^h_j(k;β')` has derivative `∂_βB^h_j(k;β₀)`** at `β₀ ∈ 𝓑`, `d < 2β₀`. -/
theorem AssD.hasDerivAt_Bh (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo lo hi) (hd2 : (d : ℝ) < 2 * β₀) (j : Fin (J + 1))
    (D : GridDesign d J) (N : ℕ) (m : Fin d → ℤ) :
    HasDerivAt (fun β' => Bh D bβ N β' j m) (dBh D bβ N β₀ j m) β₀ := by
  have h := A.hasDerivAt_gridB_iter' hγ hβ₀ hd2 0 (by norm_num) j D N m
  simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h
  exact h.differentiableAt.hasDerivAt

end Microergodic.C5b
