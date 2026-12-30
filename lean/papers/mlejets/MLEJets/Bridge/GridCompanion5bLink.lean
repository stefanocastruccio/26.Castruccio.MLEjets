import MLEJets.Bridge.GridCompanion5bPilot
import MLEJets.Bridge.P3MaternNuisD3
import MLEJets.GridTaper.Companion5bLamSmall
import MLEJets.GridTaper.CompanionRiemannJ

/-!
# Discharging `LinkOK5b` (Matérn-type, `p = 0`, `J = 0`)

* `abs_log_sub_log_le`: `|log x - log μ| ≤ 2|x - μ|/μ` for `|x - μ| ≤ μ/2`.
* **`linkOK5b_log`** (abstract): the log link `gₙ(x) = (log x₀ + κ(x_β), x_β)` satisfies `LinkOK5b` once the
  local scale `Δₙ` and the companion information are both of one rate `rₙ → 0`:
  `Δₙₐ ≥ c rₙ` and `√(D^e_{n,jj}) rₙ ≥ c`, with `μ₀ > 0`, `κ` locally Lipschitz at `β`, and the model identity
  `τ₀ = log μ₀ + κ(β)`.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b

noncomputable section

namespace MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `|log x - log μ| ≤ 2|x - μ|/μ` when `|x - μ| ≤ μ/2`. -/
lemma abs_log_sub_log_le {x μ : ℝ} (hμ : 0 < μ) (hx : |x - μ| ≤ μ / 2) :
    |Real.log x - Real.log μ| ≤ 2 / μ * |x - μ| := by
  have hx0 : μ / 2 ≤ x := by have := (abs_le.1 hx).1; linarith
  have hxp : 0 < x := by linarith
  rw [← Real.log_div hxp.ne' hμ.ne', abs_le]
  constructor
  · -- `log(x/μ) ≥ 1 - μ/x ≥ -2|x-μ|/μ`
    have h1 : Real.log (μ / x) ≤ μ / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (x / μ) = -Real.log (μ / x) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : μ / x - 1 ≤ 2 / μ * |x - μ| := by
      rw [div_sub_one hxp.ne', div_le_iff₀ hxp]
      have : μ - x ≤ |x - μ| := by rw [abs_sub_comm]; exact le_abs_self _
      have h4 : |x - μ| ≤ 2 / μ * |x - μ| * x := by
        have : 1 ≤ 2 / μ * x := by rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
        nlinarith [abs_nonneg (x - μ)]
      linarith
    linarith
  · have h1 : Real.log (x / μ) ≤ x / μ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : x / μ - 1 ≤ 2 / μ * |x - μ| := by
      rw [div_sub_one hμ.ne']
      have : x - μ ≤ |x - μ| := le_abs_self _
      have h5 : (x - μ) / μ ≤ |x - μ| / μ := div_le_div_of_nonneg_right this hμ.le
      have h6 : |x - μ| / μ ≤ 2 / μ * |x - μ| := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (x - μ)]) hμ.le
      linarith
    linarith

/-- The log link for `p = 0`, `J = 0`: `gₙ(x) = (log x₀ + κ(x_β), x_β)` in the jet coordinates `(τ, β)`. -/
def logLink (κ : ℝ → ℝ) (z : Fin 0 → ℝ) (x : Fin (0 + 2) → ℝ) : P3Vec (0 + 2) :=
  ofJet ((Real.log (x 0) + κ (x 1), z, x 1) : Jet 0)

lemma ofJet_zero_apply0 (x : Jet 0) : (ofJet x).ofLp 0 = x.1 := by simp [ofJet]

lemma ofJet_zero_apply1 (x : Jet 0) : (ofJet x).ofLp 1 = x.2.2 := by
  simp [ofJet]; rfl

lemma snoc_zero_apply0 (μ : Fin 1 → ℝ) (β : ℝ) : C5b.snoc μ β 0 = μ 0 := by
  simp [C5b.snoc]

lemma snoc_zero_apply1 (μ : Fin 1 → ℝ) (β : ℝ) : C5b.snoc μ β 1 = β := by
  simp [C5b.snoc]; rfl

/-- `|Δ⁻¹e| ≤ M/c` from `|e| ≤ Mr`, `Δ ≥ cr`, `r ≥ 0`. -/
lemma abs_inv_mul_le_of_rate {Δ e r c M : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hM : 0 ≤ M) (hΔ : c * r ≤ Δ)
    (he : |e| ≤ M * r) : |Δ⁻¹ * e| ≤ M / c := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have : e = 0 := abs_nonpos_iff.1 (by simpa using he)
    simp [this]; positivity
  · have hΔp : 0 < Δ := lt_of_lt_of_le (mul_pos hc hpos) hΔ
    rw [abs_mul, abs_inv, abs_of_pos hΔp, inv_mul_le_iff₀ hΔp, mul_div_assoc', le_div_iff₀ hc]
    calc |e| * c ≤ M * r * c := mul_le_mul_of_nonneg_right he hc.le
      _ = M * (c * r) := by ring
      _ ≤ M * Δ := mul_le_mul_of_nonneg_left hΔ hM
      _ = Δ * M := mul_comm _ _

lemma scaledV_apply {q : ℕ} (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (n : ℕ) (v : P3Vec q) (a : Fin q) :
    (scaledV Δ ϑ0 n v).ofLp a = (Δ n a)⁻¹ * (v.ofLp a - ϑ0.ofLp a) := rfl

/-- **`LinkOK5b` for the log link** (`p = 0`, `J = 0`): `gₙ(x) = (log x₀ + κ(x_β), x_β)` maps companion coordinates
within `K` of `θ₀ = (μ₀, β)` in the normed scale to a bounded local-scale error, when `μ₀ > 0`, `τ₀ = log μ₀ + κ(β)`,
`κ` is Lipschitz near `β`, and for one rate `rₙ → 0` the local scale satisfies `Δₙₐ ≥ c rₙ` and the companion
information `√(D^e_{n,jj}) rₙ ≥ c > 0`. -/
theorem linkOK5b_log {Δ Dg : ℕ → Fin (0 + 2) → ℝ} {μ : Fin 1 → ℝ} {β τ₀ : ℝ} {z : Fin 0 → ℝ}
    {κ : ℝ → ℝ} (hμ : 0 < μ 0) (hτ : τ₀ = Real.log (μ 0) + κ β)
    (hκ : ∃ Lκ ε : ℝ, 0 < ε ∧ ∀ y, |y - β| ≤ ε → |κ y - κ β| ≤ Lκ * |y - β|)
    (r : ℕ → ℝ) (hr0 : Tendsto r atTop (𝓝 0)) {cΔ cD : ℝ} (hcΔ : 0 < cΔ) (hcD : 0 < cD)
    (hΔ : ∀ᶠ n in atTop, ∀ a, cΔ * r n ≤ Δ n a)
    (hD : ∀ᶠ n in atTop, 0 ≤ r n ∧ ∀ j, cD ≤ Real.sqrt (Dg n j) * r n) :
    LinkOK5b Δ (ofJet ((τ₀, z, β) : Jet 0)) Dg (C5b.snoc μ β) (fun _ => logLink κ z) := by
  refine linkOK5b_of_rates (fun n _ => r n) hcD (hD.mono fun n hn j => ⟨hn.1, hn.2 j⟩) ?_
  intro K
  obtain ⟨Lκ, ε, hε, hL⟩ := hκ
  set A := |K|
  have hA : 0 ≤ A := abs_nonneg K
  set M0 := (2 / μ 0 + |Lκ|) * A
  have hM0 : 0 ≤ M0 := by positivity
  refine ⟨M0 / cΔ + A / cΔ, ?_⟩
  have hsmall : ∀ᶠ n in atTop, A * r n ≤ min (μ 0 / 2) ε := by
    have h1 : Tendsto (fun n => A * r n) atTop (𝓝 0) := by simpa using hr0.const_mul A
    exact h1.eventually (ge_mem_nhds (lt_min (by linarith) hε))
  filter_upwards [hΔ, hD, hsmall] with n hΔn hDn hsn x hx
  have hr : 0 ≤ r n := hDn.1
  have hx0 : |x 0 - μ 0| ≤ A * r n := by
    have := hx 0; rw [snoc_zero_apply0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hr)
  have hx1 : |x 1 - β| ≤ A * r n := by
    have := hx 1; rw [snoc_zero_apply1] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hr)
  have hlog := abs_log_sub_log_le hμ (hx0.trans (hsn.trans (min_le_left _ _)))
  have hk := hL (x 1) (hx1.trans (hsn.trans (min_le_right _ _)))
  have e0 : |(logLink κ z x).ofLp 0 - (ofJet ((τ₀, z, β) : Jet 0)).ofLp 0| ≤ M0 * r n := by
    rw [logLink, ofJet_zero_apply0, ofJet_zero_apply0, hτ]
    have : Real.log (x 0) + κ (x 1) - (Real.log (μ 0) + κ β) =
        (Real.log (x 0) - Real.log (μ 0)) + (κ (x 1) - κ β) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have h2 : Lκ * |x 1 - β| ≤ |Lκ| * (A * r n) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Lκ) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
    have h3 : 2 / μ 0 * |x 0 - μ 0| ≤ 2 / μ 0 * (A * r n) :=
      mul_le_mul_of_nonneg_left hx0 (by positivity)
    have : M0 * r n = 2 / μ 0 * (A * r n) + |Lκ| * (A * r n) := by simp only [M0]; ring
    rw [this]; linarith
  have e1 : |(logLink κ z x).ofLp 1 - (ofJet ((τ₀, z, β) : Jet 0)).ofLp 1| ≤ A * r n := by
    rw [logLink, ofJet_zero_apply1, ofJet_zero_apply1]; exact hx1
  refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans ?_
  rw [Fin.sum_univ_two]
  refine add_le_add ?_ ?_
  · rw [scaledV_apply]; exact abs_inv_mul_le_of_rate hcΔ hr hM0 (hΔn 0) e0
  · rw [scaledV_apply]; exact abs_inv_mul_le_of_rate hcΔ hr hA (hΔn 1) e1

/-- `√(c/C) ≤ √G (CX)^{-1/2}` from `cX ≤ G` (`c, C, X > 0`). -/
lemma sqrt_div_le_sqrt_mul_rpow {c C X G : ℝ} (hc : 0 < c) (hC : 0 < C) (hX : 0 < X) (hG : c * X ≤ G) :
    Real.sqrt (c / C) ≤ Real.sqrt G * (C * X) ^ (-(1 : ℝ) / 2) := by
  have hCX : 0 < C * X := mul_pos hC hX
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hCX.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 hCX), ← Real.sqrt_mul (div_nonneg hc.le hC.le)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, show C * X / C = X by field_simp]
  exact hG

/-! ### The companion information is of order `h^{-d}` in both coordinates (`J = 0`) -/

section info

variable {d : ℕ} {D : GridDesign d 0} {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (0 + 1) → ℝ} {β : ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}

/-- **`D^e_{N,jj} ≥ c h^{-d}` for `j = μ₀, β`** (`J = 0`): from 5(a)'s Gram rate for `a^h_0` (`γ₀ = 0`) and
5(b)(2) (`thm5b'_diag`, which uses `μ₀ ≠ 0` and `∫(2log(|u|/cπ) - L_c)² > 0`). -/
theorem aE_diag_lower (R : C5b.RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : C5b.AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ j, c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) j := by
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  -- `j = 0`
  have hγ0 : γ 0 = 0 := Mo.gamma_zero
  obtain ⟨c0, hc0, h0⟩ := Mo.diag_rate_interior 0 (by rw [hγ0]; linarith)
  -- `j = β`
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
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
  refine ⟨min c0 (κ / 2), lt_min hc0 (by positivity), ?_⟩
  filter_upwards [h0, hDlow] with N hN0 hNb j
  have hp : 0 ≤ D.h N ^ (-(d : ℝ)) := (Real.rpow_pos_of_pos (hh N) _).le
  fin_cases j
  · have e := C5b.gramDiag_aE_castSucc D bβ μ β N 0
    have e2 : (C5b.withBasis D (bβ β)).h N ^ (2 * γ 0 - d) = D.h N ^ (-(d : ℝ)) := by
      rw [hγ0]; congr 1; ring
    rw [e2] at hN0
    show _ ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) (Fin.castSucc 0)
    rw [e]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans hN0
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans hNb

end info

/-! ### The Matérn `(τ, β)` norming is at least of order `h^{d/2}` -/

section maternDelta

open MLEJets.Bridge.MaternNuisD3

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- **`Δ_{h,aa} ≥ (C h^{-d})^{-1/2}`** for the Matérn `(τ, β)` jet at a range `a > 0` (`d ≥ 1`, `d < 2β₀`): the
upper bound `J_{h,aa} ≤ C h^{-d}` from the change of variables `ω = w/h` (`Jh_eq`) and the square-integrable
domination of the rescaled symbols (`gammaSInputs_tb`). -/
theorem centDelta_nL_ge (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ a : Fin (0 + 2),
      (C * h n ^ (-(d : ℝ))) ^ (-(1 : ℝ) / 2) ≤ centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n a := by
  set V := (volume (closure Dd)).toReal
  have hd0 : 0 < d := by omega
  have hT : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have H := gammaSInputs_tb (d := d) hd hDd0 hβ ha.le hh hT
  obtain ⟨Dm, hDi, hdom⟩ := H.dom
  set cD := V / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  set C := cD * ∫ w, Dm w ^ 2 ∂μc d + 1
  have hI0 : 0 ≤ ∫ w, Dm w ^ 2 ∂μc d := integral_nonneg fun w => sq_nonneg _
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdom 0 (by simp), hdom 2 (by simp)] with n hn0 hn2 a
  have hpos := centDelta_pos (nassF (d := d) ha τ₀ β₀) hd hh hh1 hDd0 (nhG_seq hd ha hβ hDd0 hh hh1 htend) n a
  set J := V / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) (h n) 0,
    centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω * centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω with hJdef
  have hΔ : centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n a = J ^ (-(1 : ℝ) / 2) := rfl
  rw [hΔ] at hpos ⊢
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ ∫ ω in gridCube (d := d) (h n) 0,
        centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω * centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω :=
      integral_nonneg fun ω => mul_self_nonneg _
    have := pi_pos
    positivity
  have hJpos : 0 < J := by
    rcases hJ0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h0
  have hJeq : J = cD * (h n ^ d)⁻¹ * (scl (h n) (emb a) * scl (h n) (emb a)) *
      ∫ w, gSymb (e.ofLp 0) β₀ (h n) w (emb a) * gSymb (e.ofLp 0) β₀ (h n) w (emb a) ∂μc d := by
    rw [hJdef, centJ_nL ha hβ (hh n) V a, Jh_eq hd0 hβ ha.le (hh n)]
  have hscl : scl (h n) (emb a) = 1 := by fin_cases a <;> simp [emb, scl]
  have hint : ∫ w, gSymb (e.ofLp 0) β₀ (h n) w (emb a) * gSymb (e.ofLp 0) β₀ (h n) w (emb a) ∂μc d ≤
      ∫ w, Dm w ^ 2 ∂μc d := by
    have hdm : ∀ᵐ w ∂μc d, |gSymb (e.ofLp 0) β₀ (h n) w (emb a)| ≤ Dm w := by
      fin_cases a
      · exact hn0
      · exact hn2
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => mul_self_nonneg _) hDi ?_
    filter_upwards [hdm] with w hw
    have := abs_mul_abs_self (gSymb (e.ofLp 0) β₀ (h n) w (emb a))
    have h0 := abs_nonneg (gSymb (e.ofLp 0) β₀ (h n) w (emb a))
    nlinarith
  have hX : (h n ^ d)⁻¹ = h n ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg (hh n).le, Real.rpow_natCast]
  have hXp : 0 < h n ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (hh n) _
  have hJle : J ≤ C * h n ^ (-(d : ℝ)) := by
    rw [hJeq, hscl, mul_one, mul_one, hX]
    calc cD * h n ^ (-(d : ℝ)) * ∫ w, gSymb (e.ofLp 0) β₀ (h n) w (emb a) *
          gSymb (e.ofLp 0) β₀ (h n) w (emb a) ∂μc d
        ≤ cD * h n ^ (-(d : ℝ)) * ∫ w, Dm w ^ 2 ∂μc d :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ C * h n ^ (-(d : ℝ)) := by
          have : cD * h n ^ (-(d : ℝ)) * ∫ w, Dm w ^ 2 ∂μc d =
              (cD * ∫ w, Dm w ^ 2 ∂μc d) * h n ^ (-(d : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by simp only [C]; linarith) hXp.le
  exact Real.rpow_le_rpow_of_nonpos hJpos hJle (by norm_num)

end maternDelta

/-! ### `LinkOK5b` for the Matérn `(τ, β)` jet -/

section maternLink

open MLEJets.Bridge.MaternNuisD3

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- **`LinkOK5b` discharged for Matérn, `p = 0`, `J = 0`**: the norming `Δ_h` of the Matérn `(τ, β)` jet at the
working range `a* > 0` (`centDelta`), the companion design `D` on the same grid (`D.h = h`), the companion's
conditions (`RegC2`, `GridModelPaper` at the true `β`, `AssD`), `μ₀ > 0`, the model identity
`τ₀ = log μ₀ + κ(β)` and `κ` Lipschitz near `β` give `LinkOK5b` for the log link `gₙ(x) = (log x₀ + κ(x_β), x_β)`.
Rate `rₙ = (C h^{-d})^{-1/2}`: `Δ ≥ rₙ` (`centDelta_nL_ge`), `√(D^e_{jj}) rₙ ≥ √(c/C)` (`aE_diag_lower`). -/
theorem linkOK5b_nL (hd : 1 ≤ d) {ηs : P3Vec 1} (ha : 0 < ηs.ofLp 0) {τ₀ β : ℝ} (hβ : (d : ℝ) < 2 * β)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {D : GridDesign d 0} (hDh : ∀ n, D.h n = h n) {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {f : Freq d → ℝ} {μ : Fin (0 + 1) → ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}
    (R : C5b.RegC2 bβ eβ f lo hi) (Mo : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : C5b.AssD bβ eβ ℓ lo hi β γ γR) (hμ : 0 < μ 0) {κ : ℝ → ℝ} (hτ : τ₀ = Real.log (μ 0) + κ β)
    (hκ : ∃ Lκ ε : ℝ, 0 < ε ∧ ∀ y, |y - β| ≤ ε → |κ y - κ β| ≤ Lκ * |y - β|) :
    LinkOK5b (centDelta Dd (nL (d := d) ηs) (nX0 τ₀ β) h) (ofJet (nX0 τ₀ β))
      (fun n => gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) (fun _ => logLink κ 0) := by
  obtain ⟨C, hC, hΔ⟩ := centDelta_nL_ge (τ₀ := τ₀) hd ha hβ hDd0 hh hh1 htend
  obtain ⟨c, hc, hD⟩ := aE_diag_lower R Mo A
  set r : ℕ → ℝ := fun n => (C * h n ^ (-(d : ℝ))) ^ (-(1 : ℝ) / 2)
  have hr : ∀ n, r n = C ^ (-(1 : ℝ) / 2) * h n ^ ((d : ℝ) / 2) := by
    intro n
    simp only [r]
    rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos (hh n) _).le, ← Real.rpow_mul (hh n).le]
    congr 2; ring
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have t1 : Tendsto (fun n => h n ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2.le)).tendsto).comp htend
      rwa [Real.zero_rpow hd2.ne'] at this
    have := t1.const_mul (C ^ (-(1 : ℝ) / 2))
    rw [mul_zero] at this
    exact this.congr fun n => (hr n).symm
  have hrpos : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (mul_pos hC (Real.rpow_pos_of_pos (hh n) _)).le _
  exact linkOK5b_log (z := 0) hμ hτ hκ r hr0 one_pos (Real.sqrt_pos.2 (div_pos hc hC))
    (hΔ.mono fun n hn a => by rw [one_mul]; exact hn a)
    (hD.mono fun n hn => ⟨hrpos n, fun j => by
      have := hn j
      rw [hDh] at this
      exact sqrt_div_le_sqrt_mul_rpow hc hC (Real.rpow_pos_of_pos (hh n) _) this⟩)

end maternLink

/-! ### Main-text `thm:grid`(c)(b) for Matérn with the companion 5(b) pilot, the link discharged -/

section maternGrid

open MLEJets.Bridge.MaternNuisD3 GaussianLean.L2Compression MLEJets.Partials19b GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **Main-text `thm:grid`(c)(b) for the Matérn `(τ, β)` jet (range a nuisance, `1 ≤ d ≤ 3`) with the pilot of
companion Theorem 5(b)**: `grid_paper_F_unknown_companion5b` for `L = nL`, `x₀ = (τ₀, β₀)`, `J = 0`, with the link
`LinkOK5b` discharged (`linkOK5b_nL`) for the log link `gₙ(x) = (log x₀ + κ(x_β), x_β)`; Assumptions E–H and G at
`a*` are derived (`nassHS`, `nhG_seq`, `nhG2`, `gram2_posDef`). Kept: the design, companion Theorem 5(b)
(`h5 : Thm5b'`) and its conditions for `f = exp L_{η₀}(ϑ₀,·)` on the same grid, the ratio-pilot tuning range,
`μ₀ > 0` and the model identity `τ₀ = log μ₀ + κ(β₀)` with `κ` Lipschitz near `β₀`. -/
theorem grid_paper_F_unknown_companion5b_matern (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {μ : Fin (0 + 1) → ℝ} {γc : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : C5b.Thm5b' (gridDes h N m Lc K₀ cc χ (bβ β₀)) bβ eβ ℓ (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) μ β₀ γc γR
      lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) lo hi)
    (Mc : GridModelPaper (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β₀)) (bβ β₀))
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) μ (eβ β₀) β₀ γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β₀ γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    (hμ : 0 < μ 0) {κ : ℝ → ℝ} (hτ : τ₀ = Real.log (μ 0) + κ β₀)
    (hκ : ∃ Lκ ε : ℝ, 0 < ε ∧ ∀ y, |y - β₀| ≤ ε → |κ y - κ β₀| ≤ Lκ * |y - β₀|) :
    type_of% (fun Ihat T =>
      grid_paper_F_unknown_companion5b (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
        (nX0_mem τ₀ β₀) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A h5 hreg Mc hD hη1 hη2
        (linkOK5b_nL hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend (fun _ => rfl) hreg Mc hD hμ hτ hκ)
        Ihat T) :=
  fun Ihat T =>
      grid_paper_F_unknown_companion5b (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
        (nX0_mem τ₀ β₀) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A h5 hreg Mc hD hη1 hη2
        (linkOK5b_nL hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend (fun _ => rfl) hreg Mc hD hμ hτ hκ)
        Ihat T

end maternGrid

end MLEJets.Bridge
