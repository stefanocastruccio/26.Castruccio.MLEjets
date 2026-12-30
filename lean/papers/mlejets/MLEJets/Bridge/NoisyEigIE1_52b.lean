import MLEJets.Bridge.P2NoisyIE_51m

/-!
# `noisy_eigBdd_eta_IE` with `JetInfoLower` at the one nuisance used

`noisy_eigBdd_eta_IE1_52b`: the 51m proof with the hypothesis `∀ η ∈ H', (P.rebase hη).JetInfoLower` replaced by
the same condition at the given `η` only. At `η = η₀` it is `JetInfoLower` itself (definitionally), so the noisy
REML results with the nuisance fixed at the truth no longer need `JetInfoLower` at other nuisances.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **Field (F4) at one `η ∈ H'` on the noisy model, `JetInfoLower` needed at `η` only** (copy of
`noisy_eigBdd_eta_IE`, whose proof uses `hjetη` at the given `η` only) (`prop:nlorders` with `prop:nlnoise`): with the natural
norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the normed information `Γₙ(η)` has eigenvalues in a fixed `[c,C]` for
all large `n`. Hypotheses: those of `noisy_lamMinimax_paper` (the paper's conditions at the truth, quasi-uniform
designs), and the conditions of `ass:nlnondeg` (`SlowVar`, the score-symbol gradient bounds, `b_a(K)²`, the Gram
condition) at the true parameter `(ϑ₀,η)`. -/
theorem noisy_eigBdd_eta_IE1_52b (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E}
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hjet1 : (P.rebase hη).JetInfoLower K x σ0sq)
    :
    EigBdd fun n => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set P' := P.rebase hη
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set I0 := P.rawInfo K x σ0sq
  set I1 := P'.rawInfo K x σ0sq
  set Δ := P.natΔ K x σ0sq
  have hJ : ∀ n j, P'.Jε K n j = P.Jε K n j := fun _ _ => rfl
  obtain ⟨c0, hc0, hlo0⟩ := P.hinfo_of_jetInfoLower K x σ0sq hjet
  obtain ⟨c1, hc1, hlo1⟩ := hjet1
  obtain ⟨Cu0, hCu0, hup0⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  obtain ⟨Cu1, hCu1, hup1⟩ := P'.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  have hee0 := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have hee1 := P'.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  obtain ⟨Cx, hCx, hcr1⟩ := P'.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hσ2 : 0 < 2 * σ0sq ^ 2 := by positivity
  -- `ν/2 ≤ I_εε ≤ 2ν`, `ν = Kₙ/(2σ⁴)`, at `η₀` and at `η`
  have hband : ∀ {f : ℕ → ℝ}, Tendsto (fun n => f n / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2))) atTop (𝓝 1) →
      ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 ≤ f n ∧
        f n ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := fun {f} hf => by
    filter_upwards [hf.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    obtain ⟨h1, h2⟩ := hn
    rw [lt_div_iff₀ hν] at h1
    rw [div_lt_iff₀ hν] at h2
    constructor <;> linarith
  have hb0 := hband hee0
  have hb1 := hband hee1
  have hpos0 : ∀ᶠ n in atTop, ∀ a, 0 < I0 n a a := by
    filter_upwards [hlo0, hJpos, hb0, hKpos] with n hl hJn hb hKn a
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact lt_of_lt_of_le (mul_pos hc0 (hJn j)) (hl j)
    · have : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      exact lt_of_lt_of_le this hb.1
  have hΔsq : ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 = (I0 n a a)⁻¹ :=
    hpos0.mono fun n h a => P.natΔ_sq K x σ0sq (h a)
  have hΓ : ∀ n a b, C.covData.info n η a b = Δ n a * Δ n b * I1 n a b := fun n a b =>
    P.noisy_info_eta_eq K x σ0sq hσ hη n a b
  have hdiagΓ : ∀ᶠ n in atTop, ∀ a, C.covData.info n η a a = I1 n a a / I0 n a a := by
    filter_upwards [hΔsq] with n h a
    rw [hΓ, show Δ n a * Δ n a * I1 n a a = Δ n a ^ 2 * I1 n a a by ring, h a, inv_mul_eq_div]
  refine eigBdd_of_block (Fin.last q) (Eventually.of_forall fun n => CovData.info_posSemidef _ n η) ?_ ?_ ?_ ?_
  · -- bounded diagonal
    refine ⟨max (Cu1 / c0) 4, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hlo0, hup1, hb0, hb1, hKpos] with n hd' hp hl hu hb hb' hKn a
    rw [hd' a, div_le_iff₀ (hp a)]
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · have h1 := hu j
      rw [hJ] at h1
      have h2 := hl j
      have : Cu1 * P.Jε K n j ≤ Cu1 / c0 * I0 n (Fin.castSucc j) (Fin.castSucc j) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
      calc I1 n _ _ ≤ Cu1 / c0 * I0 n _ _ := h1.trans this
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _).le
    · calc I1 n (Fin.last q) (Fin.last q) ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := hb'.2
        _ ≤ 4 * I0 n (Fin.last q) (Fin.last q) := by linarith [hb.1]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le
  · -- the jet block
    refine ⟨c1 / Cu0, by positivity, ?_⟩
    filter_upwards [hlo1, hΔsq, hup0, hpos0] with n hl hsq hu hp v hv
    have hmat : C.covData.info n η = P2norm (Δ n) (I1 n) := by
      ext a b; rw [hΓ, P2norm_apply]; ring
    rw [hmat, P2norm_dot]
    refine le_trans ?_ (hl _ (by simp [hv]))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · simp only [Fin.lastCases_castSucc]
      rw [hJ, mul_pow, hsq]
      have hpj := hp (Fin.castSucc j)
      have h1 : 1 / Cu0 ≤ (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j := by
        rw [inv_mul_eq_div, le_div_iff₀ hpj, div_mul_eq_mul_div, one_mul, div_le_iff₀ hCu0]
        linarith [hu j]
      have h2 : c1 / Cu0 * v (Fin.castSucc j) ^ 2 =
          c1 * (1 / Cu0 * v (Fin.castSucc j) ^ 2) := by ring
      rw [h2, show (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * v (Fin.castSucc j) ^ 2 * P.Jε K n j =
        (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j * v (Fin.castSucc j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hc1.le
    · simp [hv]
  · -- the noise entry
    refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hb0, hb1] with n hd' hp hb hb'
    rw [hd' (Fin.last q), le_div_iff₀ (hp (Fin.last q))]
    linarith [hb.2, hb'.1]
  · -- the cross entries
    intro a ha
    obtain ⟨j, rfl⟩ : ∃ j, a = Fin.castSucc j := by
      rcases Fin.eq_castSucc_or_eq_last a with h | h
      · exact h
      · exact absurd h ha
    set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
    have hNd := H.Nd_div_K_tendsto hK
    set vB := (volume (ball (0 : E) 1)).toReal
    set B : ℕ → ℝ := fun n => 2 * Cx / c0 * (2 * σ0sq ^ 2) * vB * (H.Nd n / ((K n : ℕ) : ℝ))
    have hB : Tendsto B atTop (𝓝 0) := by
      have := hNd.const_mul (2 * Cx / c0 * (2 * σ0sq ^ 2) * vB)
      rw [mul_zero] at this
      exact this
    have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
      rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
      rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
      rfl
    have hsq : ∀ᶠ n in atTop, C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2 ≤ B n := by
      filter_upwards [hΔsq, hcr1 j, hlo0, hb0, hpos0, hJpos, hKpos] with n hs hc hl hb hp hJn hKn
      have hI0j := hl j
      have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      rw [hJ, show P'.s = P.s from rfl, hV] at hc
      have hNd0 : 0 ≤ H.Nd n := by simp only [H, P2CovData.P2NlMassHyp.Nd]; positivity
      have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
      calc C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2
          = I1 n (Fin.castSucc j) (Fin.last q) ^ 2 / (I0 n (Fin.castSucc j) (Fin.castSucc j) * I0 n (Fin.last q) (Fin.last q)) := by
            rw [hΓ, mul_pow, mul_pow, hs, hs]; field_simp
        _ ≤ Cx * (H.Nd n * vB * P.Jε K n j) /
            (c0 * P.Jε K n j * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2)) :=
            div_le_div₀ (mul_nonneg hCx (mul_nonneg (mul_nonneg hNd0 hvB) (hJn j).le)) hc
              (mul_pos (mul_pos hc0 (hJn j)) hν) (mul_le_mul hI0j hb.1 hν.le (hp _).le)
        _ = B n := by
          simp only [B]
          have := hJn j
          field_simp
    have hsq' : Tendsto (fun n => Real.sqrt (B n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hB
      rw [Real.sqrt_zero] at this
      exact this
    exact squeeze_zero_norm' (hsq.mono fun n h => by rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt h) hsq'

end P1ScoreFamily
end MLEJets.Bridge
end
