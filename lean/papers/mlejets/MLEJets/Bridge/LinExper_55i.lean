import MLEJets.Bridge.LinCoordTV_55i

/-!
# the experiment in the paper's coordinate (noise variance linear), and the minimax bound there

For a noisy Gaussian model `C : P2CovData (q+1) r d` in the log chart (`NoiseChart_55i`: the field density depends on
the jet coordinates only, `σ_ε² = σ₀²exp(Δ_εu_ε/σ₀²)`):

* `P2CovData.linExper_55i`: laws `v ↦ P_{noisyLinG v}`; `linExper_law_55i`: whenever `σ₀² + Δ_εv_ε > 0` the law is
  `N(0, Σ[f_v] + (σ₀² + Δ_εv_ε)I)`: the paper's local parameter `v = Δₙ⁻¹(ϑ^ε − ϑ₀^ε)`. Score and information carry the
  chain rule factor `k(v)`, which is `1` at `v = 0`, so `Zₙ` and `Γₙ` are unchanged.
* **`P2CovData.tvClose_lin_55i`**: if `Δ_ε → 0` and `KₙΔ_ε² = O(1)`, the two experiments are close (`TVClose_55i`).
* **`lamMinimaxAt_lin_55i`** (reusable): the minimax bound in the log chart gives the bound in the paper's coordinate.
* **`attainsAt_lin_55i`**: the same for attainment under the local alternatives.
* `noiseChart_P1_55i`, `noiseChart_nlBeta_55i`: the two families of the library.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
open InformationTheory WithLp
open scoped ENNReal NNReal

variable {q r d : ℕ}

/-- The noise coordinate is the last one, in the log chart, and the field density does not depend on it. -/
structure NoiseChart_55i (C : P2CovData (q + 1) r d) : Prop where
  F_jet : ∀ n (u u' : P2Vec (q + 1)) η, (∀ j : Fin q, u (Fin.castSucc j) = u' (Fin.castSucc j)) → C.F n u η = C.F n u' η
  nv_eq : ∀ n u, C.nv n u = C.σ0sq * Real.exp (C.Δ n (Fin.last q) * u (Fin.last q) / C.σ0sq)

namespace P2CovData

/-- **The Gaussian experiment in the paper's local parameter** `v = Δₙ⁻¹(ϑ^ε − ϑ₀^ε)` (noise variance linear). -/
def linExper_55i (C : P2CovData (q + 1) r d) : Exper (fun n => EuclideanSpace ℝ (Fin (C.K n))) (q + 1) (P2Vec r) where
  P n v η := C.covData.toExper.P n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v) η
  η₀ := C.covData.toExper.η₀
  L n v η ω := C.covData.toExper.L n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v) η ω
  Z := C.covData.toExper.Z
  Γ := C.covData.toExper.Γ
  sc n v η ω := fun a => (kLin_53p C.Δ C.σ0sq n v a)⁻¹ *
    C.covData.toExper.sc n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v) η ω a
  I n v η := Matrix.of fun a b => (kLin_53p C.Δ C.σ0sq n v a)⁻¹ *
    C.covData.toExper.I n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v) η a b * (kLin_53p C.Δ C.σ0sq n v b)⁻¹

variable (C : P2CovData (q + 1) r d)

/-- **The law at `v`**: `N(0, Σ[f_v] + (σ₀² + Δ_εv_ε)I)`. -/
theorem linExper_law_55i (hC : NoiseChart_55i C) (n : ℕ) (v : Fin (q + 1) → ℝ) (η : P2Vec r)
    (hv : 0 < C.σ0sq + C.Δ n (Fin.last q) * v (Fin.last q)) :
    C.linExper_55i.P n v η = multivariateGaussian 0
      (specCov volume (C.x n) (C.F n (toLp 2 v) η) + (C.σ0sq + C.Δ n (Fin.last q) * v (Fin.last q)) • 1) := by
  show multivariateGaussian 0 (specCov volume (C.x n) (C.F n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v)) η) +
    C.nv n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v)) • 1) = _
  rw [hC.nv_eq, hC.F_jet n (toLp 2 (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v)) (toLp 2 v) η
    (fun j => P1ScoreFamily.noisyLinG_castSucc C.Δ C.σ0sq n v j)]
  congr 3
  exact P1ScoreFamily.noisyLinG_noise C.Δ C.σ0sq_pos (C.Δ_pos n _) hv

lemma covLaw_55i (hC : NoiseChart_55i C) (n : ℕ) (v : Fin (q + 1) → ℝ) (η : P2Vec r) :
    C.covData.toExper.P n v η = multivariateGaussian 0 (specCov volume (C.x n) (C.F n (toLp 2 v) η) +
      (C.σ0sq * Real.exp (C.Δ n (Fin.last q) * v (Fin.last q) / C.σ0sq)) • 1) := by
  show multivariateGaussian 0 (specCov volume (C.x n) (C.F n (toLp 2 v) η) + C.nv n (toLp 2 v) • 1) = _
  rw [hC.nv_eq]

set_option maxHeartbeats 2000000 in
/-- **The log chart and the paper's coordinate give asymptotically the same experiment.** -/
theorem tvClose_lin_55i (hC : NoiseChart_55i C) (hΔ : Tendsto (fun n => C.Δ n (Fin.last q)) atTop (𝓝 0))
    (hB : ∃ B : ℝ, ∀ᶠ n in atTop, C.Δ n (Fin.last q) ^ 2 * (C.K n : ℝ) ≤ B) (η : P2Vec r) :
    TVClose_55i C.covData.toExper C.linExper_55i η where
  zero n := by
    show C.covData.toExper.P n (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n 0) η = _
    rw [P1ScoreFamily.noisyLinG_zero]
  Γ n := rfl
  ac n v := ⟨_, rfl⟩
  tv h ε hε := by
    have hσ := C.σ0sq_pos
    obtain ⟨B, hB⟩ := hB
    set y : ℕ → ℝ := fun n => C.Δ n (Fin.last q) * h (Fin.last q) / C.σ0sq with hy
    have hy0 : Tendsto y atTop (𝓝 0) := by simpa using (hΔ.mul_const (h (Fin.last q))).div_const C.σ0sq
    set Bh : ℝ := 4 * B * (h (Fin.last q) / C.σ0sq) ^ 2
    -- choose `t`
    obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ ε / 2 := by
      have h2 : 0 < min (ε / 2) 1 := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) one_pos
      have h3 : min (ε / 2) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      exact ⟨(min (ε / 2) 1).toReal, ENNReal.toReal_pos h2.ne' h3, by
        rw [ENNReal.ofReal_toReal h3]; exact min_le_left _ _⟩
    have hlim : Tendsto (fun n => ENNReal.ofReal ((1 + t⁻¹) * (Bh * y n ^ 2))) atTop (𝓝 0) := by
      have := ((hy0.pow 2).const_mul Bh).const_mul (1 + t⁻¹)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp this
    filter_upwards [hB, hy0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      hlim.eventually (ge_mem_nhds (ENNReal.div_pos hε.ne' (by norm_num) : (0 : ℝ≥0∞) < ε / 2))] with n h1 h2 h3
    have hyn : |y n| < 1 / 2 := by simpa [Real.dist_eq] using h2
    obtain ⟨hyl, hyu⟩ := abs_lt.1 hyn
    have hs0 : C.σ0sq + C.Δ n (Fin.last q) * h (Fin.last q) = C.σ0sq * (1 + y n) := by
      simp only [hy]; field_simp
    have hp : 0 < C.σ0sq * (1 + y n) := mul_pos hσ (by linarith)
    have hlaw : C.linExper_55i.P n h η = multivariateGaussian 0
        (specCov volume (C.x n) (C.F n (toLp 2 h) η) + (C.σ0sq * (1 + y n)) • 1) := by
      rw [C.linExper_law_55i hC n h η (by rw [hs0]; exact hp), hs0]
    have hlaw' := C.covLaw_55i hC n h η
    set A := specCov volume (C.x n) (C.F n (toLp 2 h) η)
    have hA : A.PosSemidef := specCov_posSemidef (μ := volume) (C.x n) (C.F_nonneg n _ η) (C.F_int n _ η)
    change C.covData.toExper.P n h η = multivariateGaussian 0 (A + (C.σ0sq * Real.exp (y n)) • 1) at hlaw'
    have hexp : |Real.exp (y n) - 1 - y n| ≤ y n ^ 2 := Real.abs_exp_sub_one_sub_id_le (by linarith)
    have hy2 : y n ^ 2 ≤ 1 / 4 := by nlinarith
    have hd : |C.σ0sq * Real.exp (y n) - C.σ0sq * (1 + y n)| ≤ C.σ0sq * y n ^ 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hσ, show Real.exp (y n) - (1 + y n) = Real.exp (y n) - 1 - y n by ring]
      exact mul_le_mul_of_nonneg_left hexp hσ.le
    have hkl := kl_noise_55i hA hp (hd.trans (by nlinarith))
    have hpos1 : 0 < C.σ0sq * Real.exp (y n) := by positivity
    have hne := AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ (posDef_add_noise hA hp)
      (posDef_add_noise hA hpos1)
    have hratio : ((C.σ0sq * Real.exp (y n) - C.σ0sq * (1 + y n)) / (C.σ0sq * (1 + y n))) ^ 2 ≤ 4 * y n ^ 2 * y n ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs]
      have e1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      have e2 : (1 : ℝ) / 4 ≤ (1 + y n) ^ 2 := by nlinarith
      calc _ ≤ (C.σ0sq * y n ^ 2) ^ 2 := e1
        _ = 4 * y n ^ 2 * y n ^ 2 * (C.σ0sq ^ 2 * (1 / 4)) := by ring
        _ ≤ 4 * y n ^ 2 * y n ^ 2 * (C.σ0sq ^ 2 * (1 + y n) ^ 2) := by gcongr
        _ = _ := by ring
    have hklB : (klDiv (multivariateGaussian 0 (A + (C.σ0sq * Real.exp (y n)) • 1))
        (multivariateGaussian 0 (A + (C.σ0sq * (1 + y n)) • 1))).toReal ≤ Bh * y n ^ 2 := by
      refine hkl.trans ((mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)).trans ?_)
      have e3 : (C.K n : ℝ) * (4 * y n ^ 2 * y n ^ 2) =
          (C.Δ n (Fin.last q) ^ 2 * (C.K n : ℝ)) * (4 * (h (Fin.last q) / C.σ0sq) ^ 2 * y n ^ 2) := by
        simp only [hy]; ring
      rw [e3]
      calc _ ≤ B * (4 * (h (Fin.last q) / C.σ0sq) ^ 2 * y n ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by simp only [Bh]; ring
    have hacn : multivariateGaussian 0 (A + (C.σ0sq * Real.exp (y n)) • 1) ≪
        multivariateGaussian 0 (A + (C.σ0sq * (1 + y n)) • 1) := (klDiv_ne_top_iff.1 hne).1
    have hti : 0 < t⁻¹ := inv_pos.2 ht
    have herr : ENNReal.ofReal (1 + t⁻¹) * klDiv (multivariateGaussian 0 (A + (C.σ0sq * Real.exp (y n)) • 1))
        (multivariateGaussian 0 (A + (C.σ0sq * (1 + y n)) • 1)) + ENNReal.ofReal t ≤ ε := by
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (by positivity)]
      calc _ ≤ ε / 2 + ε / 2 := add_le_add ((ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hklB (by positivity))).trans h3) htε
        _ = ε := ENNReal.add_halves ε
    intro f hf
    rw [hlaw, hlaw']
    obtain ⟨a1, a2⟩ := tv_of_kl_55i hacn ht hf
    exact ⟨a1.trans (add_le_add le_rfl herr), a2.trans (add_le_add le_rfl herr)⟩

lemma isProb_toExper_55i (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) :
    IsProbabilityMeasure (C.covData.toExper.P n u η) :=
  inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))

lemma ac_toExper_55i (n : ℕ) (u u' : Fin (q + 1) → ℝ) (η : P2Vec r) :
    C.covData.toExper.P n u η ≪ C.covData.toExper.P n u' η := by
  have h := AsymptoticStats.klDiv_multivariateGaussian_ne_top (C.covData.Sig n u' η) (C.covData.Sig n u η)
    (C.covData.Sig_pd n u' η) (C.covData.Sig_pd n u η)
  exact (klDiv_ne_top_iff.1 h).1

end P2CovData

/-- **The minimax bound, log chart ⟹ the paper's linear coordinate** (reusable). -/
theorem lamMinimaxAt_lin_55i (C : P2CovData (q + 1) r d) (hC : NoiseChart_55i C)
    (hΔ : Tendsto (fun n => C.Δ n (Fin.last q)) atTop (𝓝 0))
    (hB : ∃ B : ℝ, ∀ᶠ n in atTop, C.Δ n (Fin.last q) ^ 2 * (C.K n : ℝ) ≤ B) {η : P2Vec r}
    (hL : LamMinimaxAt C.covData.toExper η) : LamMinimaxAt C.linExper_55i η :=
  hL.of_tvClose_55i (fun n u => C.isProb_toExper_55i n u η) (C.tvClose_lin_55i hC hΔ hB η)

/-- **Attainment under the local alternatives, log chart ⟹ the paper's linear coordinate.** -/
theorem attainsAt_lin_55i (C : P2CovData (q + 1) r d) (hC : NoiseChart_55i C)
    (hΔ : Tendsto (fun n => C.Δ n (Fin.last q)) atTop (𝓝 0))
    (hB : ∃ B : ℝ, ∀ᶠ n in atTop, C.Δ n (Fin.last q) ^ 2 * (C.K n : ℝ) ≤ B) {η : P2Vec r}
    {T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin (q + 1) → ℝ}
    (hA : AttainsAt C.covData.toExper T η) : AttainsAt C.linExper_55i T η :=
  AttainsAt.of_tvClose_55i (fun n u => C.isProb_toExper_55i n u η) (fun n u => C.ac_toExper_55i n u 0 η)
    (C.tvClose_lin_55i hC hΔ hB η) hA

lemma noiseChart_P1_55i (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    NoiseChart_55i (P.noisyCov K x Δ hΔ σ0sq hσ) where
  F_jet n u u' η h := by
    show (fun ω => Real.exp (P.ℓ (p3Loc P.θ0 (P1ScoreFamily.jetΔ Δ n) fun i => u (Fin.castSucc i)) η ω)) =
      fun ω => Real.exp (P.ℓ (p3Loc P.θ0 (P1ScoreFamily.jetΔ Δ n) fun i => u' (Fin.castSucc i)) η ω)
    rw [show (fun i : Fin q => u (Fin.castSucc i)) = fun i => u' (Fin.castSucc i) from funext h]
  nv_eq _ _ := rfl

lemma noiseChart_nlBeta_55i (P : NlBeta.NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) : NoiseChart_55i (P.noisyCov L K x Δ hΔ σ0sq hσ) where
  F_jet n u u' η h := by
    have e : P.cpt L Δ n u = P.cpt L Δ n u' := by
      unfold NlBeta.NlBetaFamily.cpt
      rw [show (fun i : Fin q => u (Fin.castSucc i)) = fun i => u' (Fin.castSucc i) from funext h]
    show (fun ω => Real.exp (P.ℓ (P.cpt L Δ n u) η ω)) = fun ω => Real.exp (P.ℓ (P.cpt L Δ n u') η ω)
    rw [e]
  nv_eq _ _ := rfl

end MLEJets.Bridge
end
