import MLEJets.Bridge.CoverageGen_57f
import MLEJets.Bridge.PropNlbeta_56n

/-!
# standard errors and coverage for a likelihood experiment

* `SECov_57f X T ηs η`: the last sentence of `thm:efficiency`(b) for the estimator with local errors `T_n = Δ_n⁻¹(ϑ̂-ϑ₀)`, standard errors
  from the information at the estimate with the nuisance held at `ηs`, data from `P_{ϑ₀,η}`.
* **`secov_of_57f`**: it holds if the information is uniformly close to `Γ_n` near `ϑ₀` (`InfoUnif`) and `T_n` has the efficient limit law.
* `infoUnif_lin_57f`: `InfoUnif` in the coordinates with the noise variance linear.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK ProbabilityTheory
open WithLp (toLp)

variable {q : ℕ} {N : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Standard errors from the Fisher information at the estimate are asymptotically correct, and the confidence intervals have the nominal
coverage** (`thm:efficiency`(b)). `T_n = Δ_n⁻¹(ϑ̂-ϑ₀)`, `I_n(u,η*)` the information at `ϑ₀+Δ_nu` in local coordinates, data from `P_{ϑ₀,η}`:
1. `I_n(T_n,η*) - Γ_n → 0` in probability;
2. for every linear combination `b_n ≠ 0` the ratio of the estimated standard error `(bᵀI_n(T_n,η*)⁻¹b)^{1/2}` to the one from `Γ_n` tends to `1`;
3. `P(|b_nᵀT_n| ≤ z·se) → N(0,1)([-z,z])` for every `z` and every sequence of linear combinations;
4. in any coordinates `ϑ = ϑ₀ + B_nu`, `B_n` invertible for large `n` (e.g. `B_n = diag Δ_n`), information `B_n^{-T}I_nB_n^{-1}`: the interval
   `ϑ̂_a ± z(I⁻¹)_{aa}^{1/2}` covers `ϑ₀,a` with probability tending to `N(0,1)([-z,z])`. -/
structure SECov_57f (X : Exper Ω q N) (T : ∀ n, Ω n → Fin q → ℝ) (ηs η : N) : Prop where
  consistent : ∀ i j, ConvP (Pb X η) (fun n ω => X.I n (T n ω) ηs i j - X.Γ n X.η₀ i j)
  se : ∀ b : ℕ → Fin q → ℝ, (∀ n, b n ≠ 0) → ConvP (Pb X η) (fun n ω =>
    Real.sqrt (b n ⬝ᵥ ((X.I n (T n ω) ηs)⁻¹ *ᵥ b n)) / Real.sqrt (b n ⬝ᵥ ((X.Γ n X.η₀)⁻¹ *ᵥ b n)) - 1)
  cover : ∀ b : ℕ → Fin q → ℝ, (∀ n, b n ≠ 0) → ∀ z : ℝ, Tendsto (fun n => Pb X η n {ω | |b n ⬝ᵥ T n ω| ≤
    z * Real.sqrt (b n ⬝ᵥ ((X.I n (T n ω) ηs)⁻¹ *ᵥ b n))}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z)))
  coord : ∀ B : ℕ → Matrix (Fin q) (Fin q) ℝ, (∀ᶠ n in atTop, IsUnit (B n).det) → ∀ (a : Fin q) (z : ℝ),
    Tendsto (fun n => Pb X η n {ω | |(B n *ᵥ T n ω) a| ≤
      z * Real.sqrt (((B n)⁻¹ᵀ * X.I n (T n ω) ηs * (B n)⁻¹)⁻¹ a a)}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z)))

theorem secov_of_57f {X : Exper Ω q N} {η ηs : N} [hP : ∀ n, IsProbabilityMeasure (Pb X η n)] (hs : ∀ n, (X.Γ n X.η₀).IsHermitian)
    (hE : EigBdd fun n => X.Γ n X.η₀) (hc1 : ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) (hI : X.InfoUnif ηs)
    {T : ∀ n, Ω n → Fin q → ℝ}
    (hT : ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ → Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => toLp 2 (T (φ k) ω)) atTop id (fun k => Pb X η (φ k)) (multivariateGaussian 0 Γ⁻¹)) :
    SECov_57f X T ηs η := by
  classical
  have hL : EffLaw_57f (Pb X η) T (fun n => X.Γ n X.η₀) := by
    intro φ Γ hφ hΓ hpd
    refine hT φ Γ hφ (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_) hpd
    have h1 := ((hc1 i j).comp hφ.tendsto_atTop).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓ i) j)
    rw [zero_add] at h1
    exact h1.congr fun k => by simp [Function.comp]
  have hG := consist_57f hs hE hL (I := fun n u => X.I n u ηs) hI
  refine ⟨hG, fun b hb => se_ratio_57f hs hE hG hb, fun b hb z => coverage_lin_57f hs hE hL hG hb z, fun B hB a z => ?_⟩
  set B' : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => if IsUnit (B n).det then B n else 1 with hB'
  have h1 := coverage_reparam_57f hs hE hL hG (B := B') (fun n => by
    by_cases h : IsUnit (B n).det
    · simp only [B', h, ite_true]
    · simp only [B', h, ite_false]; simp) a z
  refine h1.congr' (hB.mono fun n hn => ?_)
  simp only [B', hn, ite_true]

/-- From the `AttainsBound` form (regular under every local alternative) to the limit law at the truth. -/
lemma law_of_attains_57f {X : Exper Ω q N} {η : N} [hP : ∀ n u, IsProbabilityMeasure (X.P n u η)] [hP0 : ∀ n, IsProbabilityMeasure (Pb X η n)] {T : ∀ n, Ω n → Fin q → ℝ}
    {φ : ℕ → ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (h : AsymptoticStats.AttainsBound (Ω := fun k => Ω (φ k)) (fun v k => X.P (φ k) v.ofLp η) (fun k ω => toLp 2 (T (φ k) ω)) Γ) :
    TendstoInDistribution (fun k ω => toLp 2 (T (φ k) ω)) atTop id (fun k => Pb X η (φ k)) (multivariateGaussian 0 Γ⁻¹) := by
  have h1 := h 0
  simp only [sub_zero] at h1
  exact h1

/-- Entries of a symmetric matrix with bounded eigenvalues. -/
lemma entry_eigBdd_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : EigBdd G) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ᶠ n in atTop, ∀ i j, |G n i j| ≤ CE := by
  obtain ⟨c, C, hc, h⟩ := hE
  refine ⟨2 * |C|, by positivity, h.mono fun n hn i j => ?_⟩
  refine NlBeta.entry_le_of_eigIn_56n (c := c) ?_ hc.le (fun u => ?_) i j
  · simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hs n
  · have e : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [e]; exact hn u.ofLp

set_option maxHeartbeats 1600000 in
/-- **`InfoUnif` with the noise variance linear**, from the log chart. -/
theorem infoUnif_lin_57f {r d : ℕ} (C : P2CovData (q + 1) r d) {ηs : P2Vec r} (hI : C.covData.toExper.InfoUnif ηs)
    (hE : EigBdd fun n => C.covData.toExper.Γ n C.covData.toExper.η₀) (hΔ0 : Tendsto (fun n => C.Δ n (Fin.last q)) atTop (𝓝 0)) :
    C.linExper_55i.InfoUnif ηs := by
  have hσ := C.σ0sq_pos
  obtain ⟨CE, hCE0, hent⟩ := entry_eigBdd_57f (fun n => (CovData.info_posSemidef C.covData n C.covData.η₀).isHermitian) hE
  intro B ε hε
  set δ : ℝ := min 1 (ε / (3 * (CE + 1) + 1)) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (3 * (CE + 1) + 1) ≤ ε := by
    have h1 : δ ≤ ε / (3 * (CE + 1) + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hclose := P1ScoreFamily.noisyLinG_close C.Δ hσ (fun n => C.Δ_pos n (Fin.last q)) hΔ0 |B| 1 one_pos
  have hsm : Tendsto (fun n => C.Δ n (Fin.last q) / C.σ0sq * |B|) atTop (𝓝 0) := by
    simpa using (hΔ0.div_const C.σ0sq).mul_const |B|
  filter_upwards [hI (|B| + 1) δ hδ, hclose, hent, hsm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with n h1 h2 h3 h4 v hv i j
  have hv' : ‖v‖ ≤ |B| := hv.trans (le_abs_self B)
  have hu : ‖P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v‖ ≤ |B| + 1 := by
    have h5 := h2 _ hv'
    have h6 := norm_add_le (P1ScoreFamily.noisyLinG C.Δ C.σ0sq n v - v) v
    rw [sub_add_cancel] at h6
    linarith
  have hk : ∀ i, |(kLin_53p C.Δ C.σ0sq n v i)⁻¹ - 1| ≤ δ := by
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [kLin_last_53p]
      set t := C.Δ n (Fin.last q) / C.σ0sq * v (Fin.last q) with ht
      have hp : 0 < C.Δ n (Fin.last q) / C.σ0sq := div_pos (C.Δ_pos n _) hσ
      have htb : |t| ≤ δ / 2 := by
        rw [ht, abs_mul, abs_of_pos hp]
        have h7 : |v (Fin.last q)| ≤ |B| := by
          have := norm_le_pi_norm v (Fin.last q); rw [Real.norm_eq_abs] at this
          exact this.trans hv'
        exact (mul_le_mul_of_nonneg_left h7 hp.le).trans h4.le
      have ht1 := abs_le.1 htb
      have hne : (1 + t) ≠ 0 := by linarith
      have e : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + t), div_le_iff₀ (by linarith)]
      nlinarith
    · rw [kLin_castSucc_53p]; simpa using hδ.le
  exact (NlBeta.prod_close_56n hδ.le hδ1 (hk i) (hk j) (h1 _ hu i j) (h3 i j)).trans hδε

end MLEJets.Bridge
