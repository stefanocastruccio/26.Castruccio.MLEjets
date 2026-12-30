import MLEJets.Bridge.LemPcNuisPaper_58a
import MLEJets.Bridge.P3PcLocalE

/-!
# The sets `𝒰` named in `lem:pc-nuis` (58a)

* smoothness unknown: `centSets_local_58a` (`𝒰_h = {|u| ≤ T_h}` of `lem:pc-local`), `centSets_near_58a` (`𝒰_n` of `lem:pc-near`,
  LemPcNuisPaper_58a.lean);
* smoothness known: `knownSets_local_58a` (`𝒰_h` of `lem:pc-local`), `knownSets_mle_58a` (`Δ_h⁻¹(Θ'-θ₀)`, proof of `thm:mle`).

`ThG Δ h n = min{(max_aΔ_aa)^{-1/2}, log(1/h_n)}` is the paper's `T_h`, and `|u| = ‖toLp 2 u‖` the Euclidean norm.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

variable {p q r d : ℕ}

lemma sup_le_euclid_58a (u : Fin q → ℝ) : ‖u‖ ≤ ‖(WithLp.toLp 2 u : P3Vec q)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 u : P3Vec q) i

/-- **`𝒰_h` of `lem:pc-local`, smoothness unknown**: `{|u| ≤ T_h}` satisfies the hypothesis on `𝒰` of `lem_pc_nuis_unknown_58a`, from
Assumptions E, F, the first part of G and the paper's norming `Δ_h`. -/
theorem centSets_local_58a {L₀ : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ} (hE : AssE L₀ x₀ U)
    (hF : AssF L₀ x₀ U γ) (hUo : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L₀ x ω = x.1 + L₀ (0, x.2) ω) (hd : 1 ≤ d)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD0 : 0 < (volume (closure D)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure D)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L₀ x₀ (h n) a ω * centSym L₀ x₀ (h n) a ω)) :
    CentSets_58a L₀ x₀ U h (centDelta D L₀ x₀ h)
      (fun n => {u | ‖(WithLp.toLp 2 u : P3Vec (p + 2))‖ ≤ ThG (centDelta D L₀ x₀ h) h n}) := by
  set Δ := centDelta D L₀ x₀ h
  have hΔ : ∀ n a, 0 < Δ n a := centDelta_pos hF hd hh hh1 hD0 hG
  have hcD : 0 < (volume (closure D)).toReal / (2 * π) ^ d := div_pos hD0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 h0 hΔ hcD (fun n a => rfl) hG.choose_spec
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have hΔt := centDelta_tendsto_zero hΔ0 hES
  have hsq := centDelta_beta_log_sq_tendsto_zero hd hh h0 hΔ0 hES
  set b : Fin (p + 2) := Fin.succ (Fin.last p)
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K (d := d) 1 hF hUo hUc hx₀ hLS
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  set κ := min (min ρ 1) (cmEps d x₀ / 2)
  have hκ : 0 < κ := lt_min (lt_min hρ one_pos) (by linarith)
  have hL : ∀ n, 0 ≤ Real.log (1 / h n) := fun n => Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  -- `ε_n = Δ_ββlog(1/h) ≥ T_hΔ_ββ`
  have hε : Tendsto (fun n => Δ n b * Real.log (1 / h n)) atTop (𝓝 0) := centDelta_log_tendsto_zero hh hh1 hΔ0 hES
  refine ⟨max |C₀| 2, fun n => Δ n b * Real.log (1 / h n), le_max_of_le_right zero_le_two, fun n => mul_nonneg (hΔ0 n _) (hL n), hε, ?_, ?_⟩
  · filter_upwards [hsq.eventually (ge_mem_nhds two_pos)] with n hn
    calc Δ n b * Real.log (1 / h n) * Real.log (1 / h n) = Δ n b * Real.log (1 / h n) ^ 2 := by ring
      _ ≤ 2 := hn
      _ ≤ _ := le_max_right _ _
  · filter_upwards [ThG_small h hh hh1 hΔ hΔt hsq (κ / 4) (by positivity), hsq.eventually (ge_mem_nhds one_pos)] with n hn h1n u hu
    have hus : ‖u‖ ≤ ThG Δ h n := (sup_le_euclid_58a u).trans hu
    obtain ⟨h1, h2⟩ := hn u hus
    set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * u b) with hv
    have hva : ∀ a, v a = ofJet x₀ a + Δ n a * u a := fun a => rfl
    set y := ptU_58a x₀ (h n) (Δ n) u with hy
    have hβ : y.2.2 - x₀.2.2 = Δ n b * u b := by
      show v (iBeta p) - _ = _
      rw [hva, ofJet_beta, add_sub_cancel_left]
    have hτ : y.1 - x₀.1 = Δ n 0 * u 0 + 2 * (Δ n b * u b) * Real.log (1 / h n) := by
      show v 0 + 2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n) - x₀.1 = _
      rw [hva, hva, ofJet_beta, ofJet_tau]
      show _ + 2 * (_ + Δ n b * u b - _) * _ - _ = _
      ring
    have hθ : ∀ j, y.2.1 j - x₀.2.1 j = Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j)) := fun j => by
      show v (Fin.succ (Fin.castSucc j)) - _ = _
      rw [hva]; simp [ofJet]
    have hdist : dist y x₀ < κ := by
      refine lt_of_le_of_lt (b := 3 * (κ / 4)) ?_ (by linarith)
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le ?_ (max_le ((dist_pi_le_iff (by positivity)).2 fun j => ?_) ?_)
      · rw [Real.dist_eq, hτ]
        refine (abs_add_le _ _).trans ?_
        have h3 := h1 0
        have h4 : |2 * (Δ n b * u b) * Real.log (1 / h n)| = 2 * (|Δ n b * u b| * Real.log (1 / h n)) := by
          rw [abs_mul, abs_mul 2, abs_two, abs_of_nonneg (hL n)]; ring
        rw [h4]; linarith
      · rw [Real.dist_eq, hθ]; linarith [h1 (Fin.succ (Fin.castSucc j))]
      · rw [Real.dist_eq, hβ]; linarith [h1 b]
    have hyU : y ∈ U := hsub (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hβle : |y.2.2 - x₀.2.2| ≤ Δ n b * Real.log (1 / h n) := by
      rw [hβ, abs_mul, abs_of_pos (hΔ n _)]
      have h3 := norm_le_pi_norm u b
      rw [Real.norm_eq_abs] at h3
      exact mul_le_mul_of_nonneg_left (h3.trans (hus.trans (min_le_right _ _))) (hΔ0 n _)
    refine ⟨hyU, hβle, fun ω => ?_⟩
    have hβκ : |y.2.2 - x₀.2.2| < cmEps d x₀ / 2 := by
      rw [hβ]; exact (h1 b).trans_lt (by have := min_le_right (min ρ 1) (cmEps d x₀ / 2); linarith)
    have hlog1 : |y.2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hβle (hL n)).trans ?_
      calc Δ n b * Real.log (1 / h n) * Real.log (1 / h n) = Δ n b * Real.log (1 / h n) ^ 2 := by ring
        _ ≤ 1 := h1n
    have hrat := hC₀ (h n) (hh n) (hh1 n) v ⟨⟨hyU, Metric.mem_ball.2 (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩, hβκ⟩ hlog1 ω
    have hl := one_le_lamH (h n) ω
    refine hrat.trans (add_le_add ((le_abs_self _).trans (le_max_left _ _)) (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact mul_le_mul (le_max_right _ _) hβle (abs_nonneg _) (le_max_of_le_right zero_le_two)

/-- **`𝒰_h` of `lem:pc-local`, smoothness known**: `{|u| ≤ T_h}` satisfies the hypothesis on `𝒰` of `lem_pc_nuis_known_58a`. -/
theorem knownSets_local_58a {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ') {θ₀ : P3Vec q} (hθ₀ : θ₀ ∈ Θ') {f : P3Vec q → (Fin d → ℝ) → ℝ}
    {γ : Fin q → ℝ} (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2) (hd : 1 ≤ d)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hC1 : ∃ C, ∀ n j, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ j) ω ^ 2 ≤ C * infoK_58a D f θ₀ (h n) j) :
    ∀ᶠ n in atTop, ∀ u ∈ {u : Fin q → ℝ | ‖(WithLp.toLp 2 u : P3Vec q)‖ ≤ ThG (deltaK_58a D f θ₀ h) h n},
      ptK_58a θ₀ (deltaK_58a D f θ₀ h n) u ∈ Θ' := by
  obtain ⟨hΔ, hES⟩ := env_known_58a (f := f) (θ₀ := θ₀) (D := D) hd hγ hh hh1 h0 hC1
  have hcts : Continuous fun x : Fin q → ℝ => θ₀ + (WithLp.toLp 2 x : P3Vec q) := continuous_const.add (PiLp.continuous_toLp 2 _)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (hΘ.preimage hcts) 0 (by show θ₀ + WithLp.toLp 2 0 ∈ Θ'; simpa using hθ₀)
  have hsm : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, deltaK_58a D f θ₀ h n a ≤ ε := fun a ε hε => by
    filter_upwards [(hES a).e3b ε hε] with n hn
    have := hn 0
    simpa [envM_58a, envM_zero_58a] using this
  filter_upwards [eventually_abs_mul_le_of_Th hΔ hsm (T := ThG (deltaK_58a D f θ₀ h) h) (fun n => min_le_left _ _) (ρ / 2) (by positivity)]
    with n hn u hu
  refine hsub (mem_ball_zero_iff.2 (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ ρ / 2 by positivity)).2 fun b => ?_) (by linarith)))
  exact hn u ((sup_le_euclid_58a u).trans hu) b

/-- **`Δ_h⁻¹(Θ'-θ₀)`** (proof of `thm:mle`) satisfies the hypothesis on `𝒰` of `lem_pc_nuis_known_58a`, for every norming `δ`. -/
theorem knownSets_mle_58a (Θ' : Set (P3Vec q)) (θ₀ : P3Vec q) (δ : ℕ → Fin q → ℝ) (hδ : ∀ n a, 0 < δ n a) :
    ∀ᶠ n in atTop, ∀ u ∈ {u : Fin q → ℝ | ∃ θ ∈ Θ', ∀ a, u a = (δ n a)⁻¹ * (θ a - θ₀ a)}, ptK_58a θ₀ (δ n) u ∈ Θ' :=
  Eventually.of_forall fun n u hu => by
    obtain ⟨θ, hθ, hu⟩ := hu
    have : ptK_58a θ₀ (δ n) u = θ := by
      ext a
      show θ₀ a + δ n a * u a = θ a
      rw [hu a, mul_inv_cancel_left₀ (hδ n a).ne']; ring
    rw [this]; exact hθ

end MLEJets.Bridge
