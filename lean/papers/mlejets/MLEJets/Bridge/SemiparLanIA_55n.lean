import MLEJets.Bridge.SemiparRowBundle_55m

/-! (see `VERIFICATION.md`) -/

set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
section Gen
variable {q : ℕ} {N : Type*} {K : ℕ → ℕ}
set_option maxHeartbeats 1000000 in
theorem lan_rescale_gen_55n (D D' : CovData K q N) (e : N) (h0 : D.η₀ = e) (h0' : D'.η₀ = e) (Δ Δ' : ℕ → Fin q → ℝ) {C : ℝ}
    (hev : ∀ᶠ n in atTop, ∀ a, Δ n a ≠ 0 ∧ |Δ' n a / Δ n a| ≤ C)
    (hS : ∀ n u v, (∀ a, Δ' n a * u a = Δ n a * v a) → D'.Sig n u e = D.Sig n v e)
    (hz : ∀ n (u v : Fin q → ℝ), (∀ a, Δ' n a * u a = Δ n a * v a) → ∀ ω, u ⬝ᵥ D'.score n e ω = v ⬝ᵥ D.score n e ω)
    (hq : ∀ n u v, (∀ a, Δ' n a * u a = Δ n a * v a) → quad (D'.info n e) u = quad (D.info n e) v)
    (hL : LANAt D.toExper e) (hZ : ScoreCLT D.toExper) :
    LANAt D'.toExper e ∧ ScoreCLT D'.toExper := by
  classical
  have key : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → ∃ v : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖v n‖ ≤ T) ∧
      ∀ᶠ n in atTop, ∀ a, Δ' n a * u n a = Δ n a * v n a := by
    rintro u ⟨T, hT⟩
    have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
    refine ⟨fun n => if ∀ a, Δ n a ≠ 0 ∧ |Δ' n a / Δ n a| ≤ C then fun a => Δ' n a / Δ n a * u n a else 0,
      ⟨|C| * T, fun n => ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((h a).2.trans (le_abs_self C)) ((norm_le_pi_norm (u n) a).trans (hT n)) (abs_nonneg _) (abs_nonneg _)
      · simp; positivity
    · filter_upwards [hev] with n h a
      have := (h a).1
      simp only [ite_eq_left h]; field_simp
  have hP : Pb D'.toExper e = Pb D.toExper e := funext fun n => by
    show ProbabilityTheory.multivariateGaussian 0 (D'.Sig n 0 e) = ProbabilityTheory.multivariateGaussian 0 (D.Sig n 0 e)
    rw [hS n 0 0 (by simp)]
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := key u hu
    intro ε hε
    have h1 := hL v hv ε hε
    refine Tendsto.congr' ?_ h1
    filter_upwards [huv] with n h
    have hl : ∀ (a b : Fin q → ℝ), (∀ i, Δ' n i * a i = Δ n i * b i) → ∀ ω, D'.logLik n a e ω = D.logLik n b e ω := by
      intro a b hab ω
      unfold CovData.logLik
      rw [h0, h0', hS n a b hab, hS n 0 0 (fun _ => by simp only [Pi.zero_apply, mul_zero])]
    have hf : (fun ω => (D'.toExper.L n (u n) e ω - D'.toExper.L n 0 e ω) - (u n ⬝ᵥ D'.toExper.Z n e ω - quad (D'.toExper.Γ n e) (u n) / 2)) =
        fun ω => (D.toExper.L n (v n) e ω - D.toExper.L n 0 e ω) - (v n ⬝ᵥ D.toExper.Z n e ω - quad (D.toExper.Γ n e) (v n) / 2) := by
      funext ω
      have a1 : D'.toExper.L n (u n) e ω = D.toExper.L n (v n) e ω := hl _ _ h ω
      have a2 : D'.toExper.L n 0 e ω = D.toExper.L n 0 e ω := hl 0 0 (fun _ => by simp only [Pi.zero_apply, mul_zero]) ω
      have a3 : u n ⬝ᵥ D'.toExper.Z n e ω = v n ⬝ᵥ D.toExper.Z n e ω := hz n _ _ h ω
      have a4 : quad (D'.toExper.Γ n e) (u n) = quad (D.toExper.Γ n e) (v n) := hq n _ _ h
      rw [a1, a2, a3, a4]
    rw [hP]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin (K n)) → ℝ => (Pb D.toExper e n) {ω | ε ≤ |f ω|}) hf.symm
  · intro t ht
    obtain ⟨v, hv, huv⟩ := key t ht
    refine (hZ v hv).congr' ?_
    filter_upwards [huv] with n h
    have hP' : Pb D'.toExper D'.toExper.η₀ n = Pb D.toExper D.toExper.η₀ n := by
      show Pb D'.toExper D'.η₀ n = Pb D.toExper D.η₀ n
      rw [h0, h0', hP]
    have e1 : quad (D'.toExper.Γ n D'.toExper.η₀) (t n) = quad (D.toExper.Γ n D.toExper.η₀) (v n) := by
      show quad (D'.info n D'.η₀) _ = quad (D.info n D.η₀) _
      rw [h0, h0', hq n _ _ h]
    have e2 : ∀ ω, t n ⬝ᵥ D'.toExper.Z n D'.toExper.η₀ ω = v n ⬝ᵥ D.toExper.Z n D.toExper.η₀ ω := by
      intro ω; show t n ⬝ᵥ D'.score n D'.η₀ ω = v n ⬝ᵥ D.score n D.η₀ ω
      rw [h0, h0', hz n _ _ h]
    rw [hP', e1]; simp only [e2]
end Gen

theorem ratio_real_55n {ι : Type*} [Finite ι] (Δ J J1 : ℕ → ι → ℝ) {c : ℝ} (hc : 0 < c) (hΔ : ∀ n a, Δ n a = 1 / √(J n a))
    (hlow : ∀ᶠ n in atTop, ∀ a, c ≤ Δ n a ^ 2 * J n a)
    (hG : ∀ a, Tendsto (fun n => Δ n a ^ 2 * J1 n a - Δ n a ^ 2 * J n a) atTop (𝓝 0)) :
    (∀ a, Tendsto (fun n => (1 / √(J1 n a)) / Δ n a) atTop (𝓝 1)) ∧
    ∀ᶠ n in atTop, ∀ a, Δ n a ≠ 0 ∧ |(1 / √(J1 n a)) / Δ n a| ≤ 2 := by
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a ∧ Δ n a ^ 2 * J n a = 1 := by
    filter_upwards [hlow] with n h a
    have h3 : 0 < Δ n a ^ 2 * J n a := hc.trans_le (h a)
    have hI : 0 < J n a := by
      by_contra hn
      exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hn)))
    rw [hΔ]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hI.le]; field_simp
  have hr : ∀ a, Tendsto (fun n => (1 / √(J1 n a)) / Δ n a) atTop (𝓝 1) := by
    intro a
    have h1 : Tendsto (fun n => Δ n a ^ 2 * J1 n a) atTop (𝓝 1) := by
      have := (hG a).add_const (1 : ℝ)
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [hpos] with n h
      rw [(h a).2]; ring
    have h2 := (h1.sqrt).inv₀ (by simp)
    rw [Real.sqrt_one, inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [hpos] with n h
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (h a).1.le, mul_inv, one_div, div_eq_mul_inv]; ring
  refine ⟨hr, ?_⟩
  have := eventually_all.2 fun a => ((hr a).abs.eventually (ge_mem_nhds (by norm_num : |(1:ℝ)| < 2)))
  filter_upwards [this, hpos] with n h h' a
  exact ⟨(h' a).1.ne', h a⟩
end MLEJets.Bridge
