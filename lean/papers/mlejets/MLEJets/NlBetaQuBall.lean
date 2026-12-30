import MLEJets.NlBetaQuQlow

/-!
# The band bound of (ID1) from `ass:nlbeta`(iv) on the ball (excision of `{|ω| < ρ}`)

Paper: `supp/part2.tex` l.551-553, `ass:nlbeta`(iv): `∫_{|ω|≤K}(f_ϑ/f₀ − 1)² ≥ cQ^{(K)}(ϑ) − C₁` with
`Q^{(K)}` in the coordinates centred at `K`. Construction 3 uses the annulus `{ρ ≤ |ω| ≤ K}`.

With `x = δ_τ − 2δ_βlog K` (the τ-coordinate centred at `K`), `Q^p_K(u) = (x² + δ_β²)K^d + Σ_{b≠τ,β}δ_b²b_{γ_b}(K)²`
(`QpT`):

* `integral_closedBall_split`: `∫_{|ω|≤K}g = ∫_{ρ≤|ω|≤K}g + ∫_{|ω|<ρ}g`; `volume_real_ball`;
* **`band_of_ball`**: if `Θρ^d(1 + log(1+K))² ≤ K^d` and `Θρ^d ≤ b_{γ_b}(K)²` (`Θ` explicit), then
  `c_iv Q^p_K ≤ ∫_{|ω|≤K}r² + C_iv` gives `(c_iv/(2e^{2B_m}))Q_K ≤ ∫_{ρ≤|ω|≤K}(r^≤)² + C_iv`. Steps (inside the
  proof): `c_K² ≤ e^{2B_m}x²` on `𝒰ₙ`, hence `Q_K ≤ e^{2B_m}Q^p_K`; on `|ω| ≤ K`,
  `(r^≤)² ≤ 3e^{2B_m}(x² + (2log(1+K) + C_F)²δ_β² + C_F²qΣ_bB_b²)`; the excision of `{|ω| < ρ}` costs at most
  `½c_iv Q^p_K`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∫_{|ω|≤K}g = ∫_{ρ≤|ω|≤K}g + ∫_{|ω|<ρ}g` for `g` integrable on `{|ω| ≤ K}`, `ρ ≤ K`. -/
theorem integral_closedBall_split {g : E → ℝ} {ρ K : ℝ} (hρK : ρ ≤ K)
    (hi : IntegrableOn g (closedBall (0 : E) K)) :
    ∫ ω in closedBall (0 : E) K, g ω =
      (∫ ω in (closedAnnulus ρ K : Set E), g ω) + ∫ ω in ball (0 : E) ρ, g ω := by
  have hU : closedBall (0 : E) K = (closedAnnulus ρ K : Set E) ∪ ball (0 : E) ρ := by
    ext ω
    simp only [mem_closedBall, dist_zero_right, mem_union, mem_ball, closedAnnulus, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h' : ρ ≤ ‖ω‖
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr (lt_of_not_ge h')
    · rintro (h | h)
      · exact h.2
      · linarith
  have hD : Disjoint (closedAnnulus ρ K : Set E) (ball (0 : E) ρ) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [mem_ball, dist_zero_right] at h2
    exact absurd h1.1 (not_le.2 h2)
  have hA : IntegrableOn g (closedAnnulus ρ K : Set E) :=
    hi.mono_set fun ω hω => by rw [mem_closedBall, dist_zero_right]; exact hω.2
  have hB : IntegrableOn g (ball (0 : E) ρ) :=
    hi.mono_set ((ball_subset_closedBall).trans (closedBall_subset_closedBall hρK))
  rw [hU, setIntegral_union hD measurableSet_ball hA hB]

lemma volume_real_ball (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball (0 : E) ρ) = ρ ^ d * volume.real (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  rw [Measure.real, Measure.real, MeasureTheory.Measure.addHaar_ball (volume : Measure E) (0 : E) hρ,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The quadratic form of `ass:nlbeta`(iv) in the log-ratio coordinates centred at `K`. -/
def QpT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (γ : Fin q → ℝ) (K : ℝ) : ℝ :=
  ((P.dlt L Δ n u P.iτ - 2 * P.dlt L Δ n u P.iβ * Real.log K) ^ 2 + P.dlt L Δ n u P.iβ ^ 2) * K ^ d +
    ∑ b, P.BvT L Δ n u b ^ 2 * bSqP d (P.γT γ b) K

set_option maxHeartbeats 2000000 in
/-- **The band bound on the annulus from `ass:nlbeta`(iv) on the ball** (see the module docstring). -/
theorem band_of_ball (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ)
    {R CF BH : ℝ} (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH) (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb K ρ c4 C4 : ℝ} (hbA : b n * Real.log (1 + A) ≤ Bb) (hK1 : 1 ≤ K)
    (hKA : K ≤ A) (hρ0 : 0 ≤ ρ) (hρK : ρ ≤ K) (hc4 : 0 < c4)
    (hs1 : 6 * Real.exp ((1 + CF) * R + BH + 2 * Bb) ^ 2 * (2 + CF) ^ 2 * (1 + q) *
        volume.real (ball (0 : E) 1) / c4 * ρ ^ d * (1 + Real.log (1 + K)) ^ 2 ≤ K ^ d)
    (hs2 : ∀ a, a ≠ P.iτ → a ≠ P.iβ → 6 * Real.exp ((1 + CF) * R + BH + 2 * Bb) ^ 2 * (2 + CF) ^ 2 * (1 + q) *
        volume.real (ball (0 : E) 1) / c4 * ρ ^ d ≤ bSqP d (γ a) K)
    (hiv : c4 * P.QpT L Δ n u γ K ≤
      (∫ ω in closedBall (0 : E) K, (P.p1CovC L Kd x Δ).rE n u P.η0 ω ^ 2) + C4) :
    c4 / (2 * Real.exp ((1 + CF) * R + BH + 2 * Bb) ^ 2) *
        ((P.cKT L Δ n u K ^ 2 + P.dlt L Δ n u P.iβ ^ 2) * K ^ d +
          ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K) ≤
      (∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) + C4 := by
  classical
  have hd0 : 0 < d := hd
  set Bm := (1 + CF) * R + BH + 2 * Bb with hBm
  have hK0 : 0 < K := by linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨hθ, hbu⟩ := hu
  have hCF := hN.CF_nonneg
  have hBH := hN.BH_nonneg
  have hR := hN.R_nonneg
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hbu
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have hBb : 0 ≤ Bb := le_trans (mul_nonneg hb0 hlogA) hbA
  set δ := P.dlt L Δ n u
  have hδβ : |δ P.iβ| ≤ b n := by
    simp only [δ, dlt]; rw [P.cptN_beta]; simpa using hbu
  have hδa : ∀ a, |δ a| ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => |P.cptN L Δ n u a - P.ϑ0 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (hN.bdd _ hθ)
  have hRR : R ≤ (1 + CF) * R := by nlinarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogKA : Real.log K ≤ Real.log (1 + A) := Real.log_le_log hK0 (by linarith)
  have hlogK1 : Real.log K ≤ Real.log (1 + K) := Real.log_le_log hK0 (by linarith)
  set x0 := δ P.iτ - 2 * δ P.iβ * Real.log K
  have hψK : |x0| ≤ Bm := by
    have h1 : |2 * δ P.iβ * Real.log K| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hlogK0]
      have : |δ P.iβ| * Real.log K ≤ b n * Real.log (1 + A) := mul_le_mul hδβ hlogKA hlogK0 hb0
      linarith
    have h2 := hδa P.iτ
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log K| := abs_sub _ _
      _ ≤ _ := by linarith
  have hE := Real.exp_pos Bm
  have hE1 : 1 ≤ Real.exp Bm := Real.one_le_exp (le_trans (abs_nonneg _) hψK)
  -- `c_K² ≤ e^{2B_m}x²`
  have hcK : P.cKT L Δ n u K ^ 2 ≤ Real.exp Bm ^ 2 * x0 ^ 2 := by
    have h := abs_exp_sub_exp_le_of_le ((le_abs_self _).trans hψK) (le_trans (abs_nonneg _) hψK)
    rw [Real.exp_zero, sub_zero] at h
    have : |P.cKT L Δ n u K| ≤ Real.exp Bm * |x0| := by simpa [cKT, x0, δ] using h
    have h0 := abs_nonneg (P.cKT L Δ n u K)
    have := pow_le_pow_left₀ h0 this 2
    rw [sq_abs, mul_pow, sq_abs] at this
    exact this
  have hBv := P.BvT_nonneg L Δ n u
  have hS0 : 0 ≤ ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := Finset.sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (bSqP_nonneg' _ _)
  have hKd : 0 ≤ K ^ d := by positivity
  have hQle : (P.cKT L Δ n u K ^ 2 + δ P.iβ ^ 2) * K ^ d + ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K ≤
      Real.exp Bm ^ 2 * P.QpT L Δ n u γ K := by
    simp only [QpT]
    have hE2 : 1 ≤ Real.exp Bm ^ 2 := by nlinarith
    have h1 : (P.cKT L Δ n u K ^ 2 + δ P.iβ ^ 2) * K ^ d ≤ Real.exp Bm ^ 2 * ((x0 ^ 2 + δ P.iβ ^ 2) * K ^ d) := by
      have : P.cKT L Δ n u K ^ 2 + δ P.iβ ^ 2 ≤ Real.exp Bm ^ 2 * (x0 ^ 2 + δ P.iβ ^ 2) := by
        nlinarith [sq_nonneg (δ P.iβ)]
      nlinarith
    have h2 : ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K ≤
        Real.exp Bm ^ 2 * ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := le_mul_of_one_le_left hS0 hE2
    have : x0 = δ P.iτ - 2 * δ P.iβ * Real.log K := rfl
    rw [mul_add]
    linarith
  -- the symbol on `{|ω| ≤ K}`
  obtain ⟨hmain, -, -⟩ := P.range_calU L Kd x Δ hN b ⟨hθ, hbu⟩ hN.η0mem
  have hrE : ∀ ω : E, (P.p1CovC L Kd x Δ).rE n u P.η0 ω =
      Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := fun ω => by
    have := P.one_add_rE L Kd x Δ n u P.η0 ω; linarith
  set Y := |x0| + |δ P.iβ| * (2 * Real.log (1 + K) + CF) + CF * ∑ a, P.BvT L Δ n u a
  set Cb := Real.exp Bm ^ 2 * Y ^ 2
  have hpt : ∀ ω : E, ‖ω‖ ≤ K → P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2 ≤ Cb := by
    intro ω hω
    have hωA : ‖ω‖ ≤ A := hω.trans hKA
    have hr : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω =
        Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := by
      simp only [rTr, ite_eq_left hωA, hrE]
    set φ := P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω
    have hφB : |φ| ≤ Bm := by
      have h1 := hmain ω
      have hl1 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + A) := Real.log_le_log (by positivity) (by linarith)
      have : b n * Real.log (1 + ‖ω‖) ≤ Bb := (mul_le_mul_of_nonneg_left hl1 hb0).trans hbA
      linarith
    have hlin := P.logratio_lin hN.conv hN.mem0 P.η0 (fun j => wP (γ j))
      (fun θ hθ => hN.Fβ θ hθ P.η0 hN.η0mem) (fun θ hθ => hN.Fj θ hθ P.η0 hN.η0mem) hθ ω
    have hsum : ∑ a, (if a = P.iτ then 0 else if a = P.iβ then CF * |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| else
        CF * |P.cptN L Δ n u a - P.ϑ0 a| * wP (γ a) ω) ≤ CF * |δ P.iβ| + CF * ∑ a, P.BvT L Δ n u a := by
      rw [Finset.mul_sum]
      have : ∀ a, (if a = P.iτ then 0 else if a = P.iβ then CF * |P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ| else
          CF * |P.cptN L Δ n u a - P.ϑ0 a| * wP (γ a) ω) ≤
          (if a = P.iβ then CF * |δ P.iβ| else 0) + CF * P.BvT L Δ n u a := fun a => by
        by_cases h1 : a = P.iτ
        · subst h1; simp only [ite_true, ite_eq_right P.τβ, zero_add]
          exact mul_nonneg hCF (hBv _)
        · by_cases h2 : a = P.iβ
          · subst h2; simp only [ite_eq_right h1, ite_true]
            have : P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ = δ P.iβ := rfl
            rw [this]; have := mul_nonneg hCF (hBv P.iβ); linarith
          · have hn : ¬(a = P.iτ ∨ a = P.iβ) := by push Not; exact ⟨h1, h2⟩
            simp only [ite_eq_right h1, ite_eq_right h2, zero_add, BvT, ite_eq_right hn]
            have hw : wP (γ a) ω ≤ 1 := hN.w1 a ω
            have : P.cptN L Δ n u a - P.ϑ0 a = δ a := rfl
            rw [this]
            have h0 : 0 ≤ CF * |δ a| := mul_nonneg hCF (abs_nonneg _)
            calc CF * |δ a| * wP (γ a) ω ≤ CF * |δ a| * 1 := mul_le_mul_of_nonneg_left hw h0
              _ = _ := by simp only [δ]; ring
      refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P.iβ, ite_eq_left (Finset.mem_univ _)]
    have hlog : |Real.log (1 + ‖ω‖) - Real.log K| ≤ Real.log (1 + K) := by
      have h0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
      have h1 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + K) := Real.log_le_log (by positivity) (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hφY : |φ| ≤ Y := by
      have e : φ = (φ - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖))) + x0 -
          2 * δ P.iβ * (Real.log (1 + ‖ω‖) - Real.log K) := by simp only [x0]; ring
      have e2 : φ - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖)) =
          P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - (P.cptN L Δ n u P.iτ - P.ϑ0 P.iτ) +
            2 * (P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖) := by simp only [φ, δ, dlt]; ring
      rw [e]
      have h3 : |2 * δ P.iβ * (Real.log (1 + ‖ω‖) - Real.log K)| ≤ 2 * |δ P.iβ| * Real.log (1 + K) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      have h4 : |φ - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖))| ≤ CF * |δ P.iβ| + CF * ∑ a, P.BvT L Δ n u a := by
        rw [e2]; exact hlin.trans hsum
      calc _ ≤ |φ - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖)) + x0| +
            |2 * δ P.iβ * (Real.log (1 + ‖ω‖) - Real.log K)| := abs_sub _ _
        _ ≤ |φ - (δ P.iτ - 2 * δ P.iβ * Real.log (1 + ‖ω‖))| + |x0| +
            |2 * δ P.iβ * (Real.log (1 + ‖ω‖) - Real.log K)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by simp only [Y]; nlinarith [abs_nonneg (δ P.iβ)]
    have hr1 : |Real.exp φ - 1| ≤ Real.exp Bm * |φ| := by
      have h := abs_exp_sub_exp_le_of_le ((le_abs_self _).trans hφB) (le_trans (abs_nonneg _) hφB)
      rwa [Real.exp_zero, sub_zero] at h
    rw [hr]
    have h0 := abs_nonneg (Real.exp φ - 1)
    have hY0 : 0 ≤ Y := (abs_nonneg _).trans hφY
    have : |Real.exp φ - 1| ≤ Real.exp Bm * Y := hr1.trans (mul_le_mul_of_nonneg_left hφY hE.le)
    have := pow_le_pow_left₀ h0 this 2
    rw [sq_abs, mul_pow] at this
    exact this
  -- integrability on `{|ω| ≤ K}`
  have hmeas : Measurable fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2 :=
    (P.measurable_rTr L Kd x Δ n u _ A).pow_const 2
  have hint : IntegrableOn (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) (closedBall (0 : E) K) :=
    Measure.integrableOn_of_bounded (measure_closedBall_lt_top).ne hmeas.aestronglyMeasurable (M := Cb)
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun ω hω => by
        rw [mem_closedBall, dist_zero_right] at hω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω hω))
  -- `r^≤ = r` on `{|ω| ≤ K}`
  have heq : ∫ ω in closedBall (0 : E) K, (P.p1CovC L Kd x Δ).rE n u P.η0 ω ^ 2 =
      ∫ ω in closedBall (0 : E) K, P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2 := by
    refine setIntegral_congr_fun measurableSet_closedBall fun ω hω => ?_
    rw [mem_closedBall, dist_zero_right] at hω
    simp only [rTr, ite_eq_left (hω.trans hKA)]
  -- the small ball
  have hball : ∫ ω in ball (0 : E) ρ, P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2 ≤
      volume.real (ball (0 : E) ρ) * Cb := by
    have hi2 : IntegrableOn (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) (ball (0 : E) ρ) :=
      hint.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall hρK))
    calc _ ≤ ∫ ω in ball (0 : E) ρ, Cb := setIntegral_mono_on hi2 (integrableOn_const (measure_ball_lt_top).ne)
          measurableSet_ball fun ω hω => by
            rw [mem_ball, dist_zero_right] at hω; exact hpt ω (by linarith)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  -- the excision is at most half of `c₄Q^p`
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hvol := volume_real_ball (d := d) hd0 hρ0
  set Θ := 6 * Real.exp Bm ^ 2 * (2 + CF) ^ 2 * (1 + q) * V / c4
  have hΘ : 0 ≤ Θ := by positivity
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set lK := Real.log (1 + K)
  have hlK : 0 ≤ lK := Real.log_nonneg (by linarith)
  set SB := ∑ a, P.BvT L Δ n u a ^ 2
  have hCS : (∑ a, P.BvT L Δ n u a) ^ 2 ≤ q * SB := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun a => P.BvT L Δ n u a)
    simpa using this
  have hY2 : Y ^ 2 ≤ 3 * ((2 + CF) ^ 2 * (1 + q)) * (x0 ^ 2 + (1 + lK) ^ 2 * δ P.iβ ^ 2 + SB) := by
    have h1 : Y ^ 2 ≤ 3 * (|x0| ^ 2 + (|δ P.iβ| * (2 * lK + CF)) ^ 2 + (CF * ∑ a, P.BvT L Δ n u a) ^ 2) := by
      simp only [Y]; nlinarith [sq_nonneg (|x0| - |δ P.iβ| * (2 * lK + CF)),
        sq_nonneg (|x0| - CF * ∑ a, P.BvT L Δ n u a),
        sq_nonneg (|δ P.iβ| * (2 * lK + CF) - CF * ∑ a, P.BvT L Δ n u a)]
    have h2 : (|δ P.iβ| * (2 * lK + CF)) ^ 2 ≤ (2 + CF) ^ 2 * (1 + q) * ((1 + lK) ^ 2 * δ P.iβ ^ 2) := by
      have : (2 * lK + CF) ^ 2 ≤ (2 + CF) ^ 2 * (1 + lK) ^ 2 := by
        have : 2 * lK + CF ≤ (2 + CF) * (1 + lK) := by nlinarith
        exact pow_le_pow_left₀ (by positivity) this 2 |>.trans (by rw [mul_pow])
      rw [mul_pow, sq_abs]
      have h1q : (2 + CF) ^ 2 * (1 + lK) ^ 2 ≤ (2 + CF) ^ 2 * (1 + q) * (1 + lK) ^ 2 := by
        have : (2 + CF) ^ 2 ≤ (2 + CF) ^ 2 * (1 + q) := le_mul_of_one_le_right (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      nlinarith [sq_nonneg (δ P.iβ)]
    have h3 : (CF * ∑ a, P.BvT L Δ n u a) ^ 2 ≤ (2 + CF) ^ 2 * (1 + q) * SB := by
      rw [mul_pow]
      have hSB : 0 ≤ SB := Finset.sum_nonneg fun a _ => sq_nonneg _
      have : CF ^ 2 * (∑ a, P.BvT L Δ n u a) ^ 2 ≤ CF ^ 2 * (q * SB) := mul_le_mul_of_nonneg_left hCS (by positivity)
      have : CF ^ 2 * (q * SB) ≤ (2 + CF) ^ 2 * (1 + q) * SB := by
        have : CF ^ 2 * q ≤ (2 + CF) ^ 2 * (1 + q) := by nlinarith
        nlinarith
      linarith
    have h4 : |x0| ^ 2 ≤ (2 + CF) ^ 2 * (1 + q) * x0 ^ 2 := by
      rw [sq_abs]; exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    nlinarith
  have hexc : volume.real (ball (0 : E) ρ) * Cb ≤ c4 / 2 * P.QpT L Δ n u γ K := by
    rw [hvol]
    simp only [QpT]
    have hc4' : c4 / 2 * Θ = 3 * Real.exp Bm ^ 2 * (2 + CF) ^ 2 * (1 + q) * V := by
      simp only [Θ]; field_simp; ring
    -- termwise
    have t1 : Θ * ρ ^ d ≤ K ^ d := by
      have : Θ * ρ ^ d ≤ Θ * ρ ^ d * (1 + lK) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
      linarith [hs1]
    have t3 : Θ * ρ ^ d * SB ≤ ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K := by
      simp only [SB]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases h : a = P.iτ ∨ a = P.iβ
      · have : P.BvT L Δ n u a = 0 := by simp [BvT, h]
        rw [this]; simp
      · push Not at h
        have hg : P.γT γ a = γ a := by simp [γT, h.1, h.2]
        rw [hg, mul_comm (P.BvT L Δ n u a ^ 2)]
        exact mul_le_mul_of_nonneg_right (hs2 a h.1 h.2) (sq_nonneg _)
    have hY2' := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ ρ ^ d * V * Real.exp Bm ^ 2)
    have e : ρ ^ d * V * Cb = ρ ^ d * V * Real.exp Bm ^ 2 * Y ^ 2 := by simp only [Cb]; ring
    have hrhs : ρ ^ d * V * Real.exp Bm ^ 2 * (3 * ((2 + CF) ^ 2 * (1 + q)) *
        (x0 ^ 2 + (1 + lK) ^ 2 * δ P.iβ ^ 2 + SB)) =
        c4 / 2 * (Θ * ρ ^ d * x0 ^ 2 + Θ * ρ ^ d * (1 + lK) ^ 2 * δ P.iβ ^ 2 + Θ * ρ ^ d * SB) := by
      rw [show c4 / 2 * (Θ * ρ ^ d * x0 ^ 2 + Θ * ρ ^ d * (1 + lK) ^ 2 * δ P.iβ ^ 2 + Θ * ρ ^ d * SB) =
        (c4 / 2 * Θ) * (ρ ^ d * (x0 ^ 2 + (1 + lK) ^ 2 * δ P.iβ ^ 2 + SB)) by ring, hc4']
      ring
    have hfin : c4 / 2 * (Θ * ρ ^ d * x0 ^ 2 + Θ * ρ ^ d * (1 + lK) ^ 2 * δ P.iβ ^ 2 + Θ * ρ ^ d * SB) ≤
        c4 / 2 * (((δ P.iτ - 2 * δ P.iβ * Real.log K) ^ 2 + δ P.iβ ^ 2) * K ^ d +
          ∑ b, P.BvT L Δ n u b ^ 2 * bSqP d (P.γT γ b) K) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a1 : Θ * ρ ^ d * x0 ^ 2 ≤ x0 ^ 2 * K ^ d := by nlinarith [sq_nonneg x0]
      have a2 : Θ * ρ ^ d * (1 + lK) ^ 2 * δ P.iβ ^ 2 ≤ δ P.iβ ^ 2 * K ^ d := by
        have := mul_le_mul_of_nonneg_right hs1 (sq_nonneg (δ P.iβ))
        simp only [Θ, lK] at this ⊢; linarith
      have : x0 = δ P.iτ - 2 * δ P.iβ * Real.log K := rfl
      rw [← this]; nlinarith
    calc ρ ^ d * V * Cb ≤ _ := by rw [e]; exact hY2'
      _ = _ := hrhs
      _ ≤ _ := hfin
  -- assemble
  have hsplit := integral_closedBall_split (g := fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) hρK hint
  have hQp0 : 0 ≤ P.QpT L Δ n u γ K := by
    simp only [QpT]; positivity
  have hfinal : c4 / 2 * P.QpT L Δ n u γ K ≤
      (∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) + C4 := by
    rw [heq] at hiv
    linarith
  have hE2 : 0 < Real.exp Bm ^ 2 := by positivity
  calc c4 / (2 * Real.exp Bm ^ 2) * ((P.cKT L Δ n u K ^ 2 + δ P.iβ ^ 2) * K ^ d +
        ∑ a, P.BvT L Δ n u a ^ 2 * bSqP d (P.γT γ a) K) ≤
      c4 / (2 * Real.exp Bm ^ 2) * (Real.exp Bm ^ 2 * P.QpT L Δ n u γ K) :=
        mul_le_mul_of_nonneg_left hQle (by positivity)
    _ = c4 / 2 * P.QpT L Δ n u γ K := by field_simp
    _ ≤ _ := hfinal

end NlBetaFamily

end MLEJets.NlBeta
