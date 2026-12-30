import MLEJets.Bridge.SemiparNoisy_52f
import MLEJets.Bridge.P2NuisStab_51p

/-!
# `thm:lk-main`(c1)–(c3) at every `η ∈ H'` for the noisy data of a `P1ScoreFamily`

* `noisyRepM_hN1seg`: (N) in the form `HN1seg (w_{γ'}) η` for the noisy representation at every `η ∈ H'` (the
  field atoms are the Part 1 symbols, `P1ScoreFamily.etaReg`; the noise atoms do not depend on `η`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- **Jet lower bound transferred by (c1)** (algebra of the paper's derivation of `ass:infoeps` at another nuisance
value, `supp/semipar.tex`): if `vᵀIₙv ≥ c₀∑v_a²J_a` on the jet span, `Δₙₐ⁻² ≤ C_uJ_a` and
`ΔₐΔ_b(I'ₙ - Iₙ)_{ab} → 0`, then `vᵀI'ₙv ≥ (c₀/2)∑v_a²J_a` on the jet span eventually. -/
theorem jetLower_of_c1_52f {q : ℕ} {I I' : ℕ → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} {J : ℕ → Fin q → ℝ}
    {Δ : ℕ → Fin (q + 1) → ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    (h1 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => J n j) a : ℝ) ≤ v ⬝ᵥ (I n *ᵥ v))
    (hJ0 : ∀ᶠ n in atTop, ∀ j, 0 ≤ J n j)
    (h2 : ∃ Cu : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, (Δ n (Fin.castSucc j))⁻¹ ^ 2 ≤ Cu * J n j)
    (h3 : ∀ a b, Tendsto (fun n => Δ n a * Δ n b * (I' n a b - I n a b)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => J n j) a : ℝ) ≤ v ⬝ᵥ (I' n *ᵥ v) := by
  obtain ⟨c₀, hc₀, hev1⟩ := h1
  obtain ⟨Cu, hev2⟩ := h2
  set Cu' := max Cu 0 with hCu'
  have hCu0 : 0 ≤ Cu' := le_max_right _ _
  set ε := c₀ / (2 * ((q + 1) * Cu' + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hev3 : ∀ᶠ n in atTop, ∀ a b, |Δ n a * Δ n b * (I' n a b - I n a b)| ≤ ε :=
    eventually_all.2 fun a => eventually_all.2 fun b => ((h3 a b).eventually
      (Metric.closedBall_mem_nhds (0 : ℝ) hε0)).mono fun n hn => by
        rwa [Real.dist_eq, sub_zero] at hn
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  filter_upwards [hev1, hev2, hev3, hJ0] with n h1n h2n h3n hJn v hv
  set W : Fin (q + 1) → ℝ := fun a => (Fin.lastCases (0 : ℝ) (fun j => J n j) a : ℝ) with hW
  set S := ∑ a, v a ^ 2 * W a with hS
  have hW0 : ∀ a, 0 ≤ W a := fun a => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hW]
    · simp [hW, hJn j]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hW0 a)
  set u : Fin (q + 1) → ℝ := fun a => v a / Δ n a with hu
  have key1 : v ⬝ᵥ (I' n *ᵥ v) - v ⬝ᵥ (I n *ᵥ v) =
      ∑ a, ∑ b, u a * u b * (Δ n a * Δ n b * (I' n a b - I n a b)) := by
    rw [← dotProduct_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have ha := (hΔ n a).ne'
    have hb := (hΔ n b).ne'
    simp only [hu, Matrix.sub_apply]
    field_simp
  have key2 : |∑ a, ∑ b, u a * u b * (Δ n a * Δ n b * (I' n a b - I n a b))| ≤ ε * (∑ a, |u a|) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul, abs_mul]
    calc |u a| * |u b| * |Δ n a * Δ n b * (I' n a b - I n a b)| ≤ |u a| * |u b| * ε :=
          mul_le_mul_of_nonneg_left (h3n a b) (by positivity)
      _ = ε * (|u a| * |u b|) := by ring
  have key3 : (∑ a, |u a|) ^ 2 ≤ (q + 1) * ∑ a, u a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |u a|)
    simpa [sq_abs] using this
  have key4 : ∑ a, u a ^ 2 ≤ Cu' * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hu, hv]
    · have hJ := h2n j
      have hJ' : (Δ n (Fin.castSucc j))⁻¹ ^ 2 ≤ Cu' * J n j :=
        hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hJn j))
      simp only [hu, hW, Fin.lastCases_castSucc, div_eq_mul_inv, mul_pow]
      calc v (Fin.castSucc j) ^ 2 * (Δ n (Fin.castSucc j))⁻¹ ^ 2 ≤ v (Fin.castSucc j) ^ 2 * (Cu' * J n j) :=
            mul_le_mul_of_nonneg_left hJ' (sq_nonneg _)
        _ = Cu' * (v (Fin.castSucc j) ^ 2 * J n j) := by ring
  have hdiff : -(ε * ((q + 1) * (Cu' * S))) ≤ v ⬝ᵥ (I' n *ᵥ v) - v ⬝ᵥ (I n *ᵥ v) := by
    rw [key1]
    have := (abs_le.1 (key2.trans (mul_le_mul_of_nonneg_left (key3.trans
      (mul_le_mul_of_nonneg_left key4 (by positivity))) hε0.le))).1
    linarith
  have hlow := h1n v hv
  have hε' : ε * ((q + 1) * (Cu' * S)) ≤ c₀ / 2 * S := by
    rw [hε]
    have hpos : 0 < 2 * ((q + 1) * Cu' + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have : (q + 1 : ℝ) * Cu' * S ≤ ((q + 1) * Cu' + 1) * S := by nlinarith
    nlinarith
  linarith

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

include hσ in
lemma zero_mem_noisyU (n : ℕ) : (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n :=
  ⟨by simpa [p3Loc_zero] using P.θ0_mem, by simp [hσ.le]⟩

/-- **(N), `HN1seg (w_{γ'}) η`, for the noisy representation** at every `η ∈ H'`. -/
lemma noisyRepM_hN1seg {η : P2Vec r} (hη : η ∈ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).HN1seg (wN P.γ') η := by
  have hseg : segment ℝ P.η0 η ⊆ P.H' := P.H'_convex.segment_subset P.η0_mem hη
  have h0 := P.zero_mem_noisyU Δ σ0sq hσ
  obtain ⟨Ce, hev⟩ := (P.etaReg K x (jetΔ Δ) (fun n a => (hΔ n _).le) (Cs := P.nCs)
    (P.Cb_le_nCb.trans (le_max_left _ _))).bd
  refine ⟨Real.exp P.Kr * P.Cℓ, hev.mono fun n hn z => ⟨?_, fun a => ?_⟩⟩
  · exact ⟨fun e => P.noisyLη Δ n 0 e z, fun e he =>
      ⟨(P.noisyLη_hasFDerivAt K x Δ hΔ σ0sq hσ n (h0 n) (hseg he) z).hasFDerivWithinAt,
        P.norm_noisyLη_le K x Δ hΔ σ0sq hσ n (h0 n) (hseg he) z⟩⟩
  · cases z with
    | inl p =>
      by_cases ha : a = Fin.last q
      · refine ⟨fun _ => 0, fun e he => ⟨?_, ?_⟩⟩
        · have e1 : (fun e => (P.noisyRepM K x Δ hΔ σ0sq hσ).dr n a 0 e (Sum.inl p)) = fun _ => 0 := by
            funext e
            show P.noisyDr Δ σ0sq n 0 e (Sum.inl p) (Pi.single a 1) = 0
            rw [noisyDr_inl]; simp [ha]
          rw [e1]; exact hasFDerivWithinAt_const _ _ _
        · simp only [norm_zero]
          exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _))
            (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a _))) (wN_nonneg _ _)
      · obtain ⟨L, hL⟩ := (hn p.1).2 (a.castPred ha)
        refine ⟨L, fun e he => ⟨?_, ?_⟩⟩
        · have e1 : (fun e => (P.noisyRepM K x Δ hΔ σ0sq hσ).dr n a 0 e (Sum.inl p)) =
              fun e => P.DrE (jetΔ Δ) n 0 e p.1 (Pi.single (a.castPred ha) 1) := by
            funext e
            show P.noisyDr Δ σ0sq n 0 e (Sum.inl p) (Pi.single a 1) = _
            rw [noisyDr_inl]; simp [ha]
          rw [e1]; exact (hL e (hseg he)).1.hasFDerivWithinAt
        · refine (hL e (hseg he)).2.trans (le_of_eq ?_)
          show P.nCs * (jetΔ Δ n (a.castPred ha) * P.m (a.castPred ha) p.1) * wN P.γ' ‖p.1‖ =
            P.nCs * (Δ n a * P.noisyEnv σ0sq n a (Sum.inl p)) * wN P.γ' ‖p.1‖
          simp [noisyEnv, jetΔ, ha]
    | inr j =>
      refine ⟨fun _ => 0, fun e he => ⟨?_, ?_⟩⟩
      · have e1 : (fun e => (P.noisyRepM K x Δ hΔ σ0sq hσ).dr n a 0 e (Sum.inr j)) =
            fun _ => (P.noisyRepM K x Δ hΔ σ0sq hσ).dr n a 0 P.η0 (Sum.inr j) := by
          funext e; rfl
        rw [e1]; exact hasFDerivWithinAt_const _ _ _
      · simp only [norm_zero]
        exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a _))) (wN_nonneg _ _)

/-- The noisy symbol derivative at `(0,η)` is the `η`-symbol `dSymbη` (the `η`-version of `noisy_Dr0`). -/
lemma noisy_Dr0_eta (η : P2Vec r) (n : ℕ) (a : Fin (q + 1)) (z : (E × Fin 2) ⊕ ℕ) :
    P.noisyDr Δ σ0sq n 0 η z (Pi.single a 1) =
      P2CovData.dSymbη (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) η n a z := by
  cases z with
  | inl p =>
    rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · subst h; simp [P2CovData.dSymbη, noisyCov, noisyDF]
    · simp only [h, dite_false, P2CovData.dSymbη, Sum.elim_inl, noisyCov, noisyDF, map_zero]
      have := Real.exp_pos (P.ℓ P.θ0 P.η0 p.1)
      show _ = _ / Real.exp (P.ℓ P.θ0 P.η0 p.1)
      field_simp
  | inr j =>
    rw [P.noisyDr_inr]
    by_cases h : a = Fin.last q
    · subst h; simp [P2CovData.dSymbη, noisyCov, nc]
    · simp [P2CovData.dSymbη, noisyCov, h]

include hΔ hσ in
/-- `∂_{u_a}f_{0,η}` is measurable and integrable for `η ∈ H'`. -/
lemma noisyDF_meas_int_eta {η : P2Vec r} (hη : η ∈ P.H') (n : ℕ) (a : Fin (q + 1)) :
    Measurable (P.noisyDF Δ n η a) ∧ Integrable (P.noisyDF Δ n η a) := by
  unfold noisyDF
  split_ifs with h
  · exact ⟨measurable_const, integrable_zero _ _ _⟩
  · refine ⟨(P.hdr (jetΔ Δ) n _ 0 η).mul (Real.measurable_exp.comp (P.meas _ _)), ?_⟩
    have hb := (P.symb_at_eta Δ hΔ σ0sq n (P.zero_mem_noisyU Δ σ0sq hσ n) hη).1 (a.castPred h)
    refine ((P.integrable_exp P.θ0 P.η0).const_mul (P.Cb * jetΔ Δ n (a.castPred h))).mono'
      ((P.hdr (jetΔ Δ) n _ 0 η).mul (Real.measurable_exp.comp (P.meas _ _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hb' := hb ω
    rw [map_zero] at hb'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hm := P.m_bd (a.castPred h) ω
    have h0 : 0 ≤ jetΔ Δ n (a.castPred h) := (hΔ n _).le
    calc |P.DrE (jetΔ Δ) n 0 η ω (Pi.single (a.castPred h) 1)| * Real.exp (P.ℓ P.θ0 P.η0 ω)
        ≤ (P.Cb * (jetΔ Δ n (a.castPred h) * P.m (a.castPred h) ω)) * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
          mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le
      _ ≤ (P.Cb * (jetΔ Δ n (a.castPred h) * 1)) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
          gcongr
          · exact P.Cb_nonneg
          · exact hm.2
      _ = _ := by ring

include hσ in
/-- **`HypCM` (the `L²` hypotheses of `thm:lk-main`(c) at `η`) for the noisy representation** at every `η ∈ H'`,
under the norming conditions (V3) and locations in a bounded set. -/
theorem noisy_hypCM_eta [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    ∃ C₀ : ℝ, ∀ η ∈ P.H', (P.noisyRepM K x Δ hΔ σ0sq hσ).HypCM (wN P.γ') C₀ d η := by
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  refine ⟨C₀, fun η hη => ?_⟩
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ)
    (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hspec := P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ (H := {η}) (singleton_subset_iff.2 hη)
  refine ⟨hL, hR, ⟨fun n => measurable_radius _, fun n => (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n 0 η).aestronglyMeasurable,
    fun n a => (P.measurable_noisyDr Δ σ0sq n a 0 η).aestronglyMeasurable⟩, h5, P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd,
    ⟨_, _, lt_min (Real.exp_pos _) (Real.exp_pos _), hspec.mono fun n hn i =>
      hn 0 (P.zero_mem_noisyU Δ σ0sq hσ n) η rfl i⟩, P.noisyRepM_hN1seg K x Δ hΔ σ0sq hσ hη⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:lk-main`(c1), (c2), (c3), (c4/c5 form) at every `η ∈ H'` for the noisy data of a `P1ScoreFamily`**, under
the norming conditions (V3), `U ∈ 𝓝ϑ₀` and locations in a bounded set: for the model `(noisyCov …).toModel A`,
`Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, and the data laws at `(ϑ₀,η)` and
`(ϑ₀,η₀)` are mutually contiguous (`L2Rep.repMatConcl` with `noisy_hypCM_eta`, then `p2_stab_of_repMat`). -/
theorem noisy_stab_eta_52f [Nontrivial E] (A : P2Atoms (q + 1) r K) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {η : P2Vec r} (hη : η ∈ P.H') :
    let M := (P.noisyCov K x Δ hΔ σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro M
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  obtain ⟨C₀, hH⟩ := P.noisy_hypCM_eta K x Δ hΔ σ0sq hσ hU hd hD hxD hK hΔ0 hnJ hnE
  have hHη := hH η hη
  have hRM := R.repMatConcl (H := {η}) hHη.1 hHη.2.1 (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact hHη)
  have hW := P2CovData.l2Rep_whitens C Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z))
  have hBeta : ∀ (e : P2Vec r), e ∈ P.H' → ∀ n a,
      (Bs.W n)⁻¹ * (C.Δ n a • C.dSig n e a) * ((Bs.W n)⁻¹)ᵀ = R.Beta n a e := fun e he n a => by
    have e1 : R.Beta n a e = l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq)
        (P2CovData.dSymbη Bs e n a) := by
      simp only [L2Rep.Beta]
      congr 1
      funext z
      exact P.noisy_Dr0_eta K x Δ hΔ σ0sq hσ e n a z
    rw [e1]
    exact P2CovData.l2Rep_repD_int_eta Bs e n a (P.noisyDF_meas_int_eta Δ hΔ σ0sq hσ he n a).1
      (P.noisyDF_meas_int_eta Δ hΔ σ0sq hσ he n a).2
  refine p2_stab_of_repMat (M := M) (Sig := fun n u => C.Sig n u C.η0) (dSig := fun n a => C.dSig n C.η0 a)
    (SigN := C.Sig) (dSigN := fun n η a => C.Δ n a • C.dSig n η a) (Eη := R.Eeta)
    (B := R.Beta) (H := {η})
    (C.isCovModel A) hRM (V := Bs.W) (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => (hW n).2.2 u C.η0) (Eventually.of_forall fun n a => ?_) (Set.mem_singleton η) (fun n => ?_)
    (Eventually.of_forall fun n a => hBeta η hη n a)
  · exact hBeta P.η0 P.η0_mem n a
  · have h := (hW n).2.2 0 η
    simp only [WithLp.toLp_zero] at h
    exact h

include hσ in
/-- **`ass:infoeps` (jet part) at every nuisance value from the truth** (the paper's route for "whatever the value of
the nuisance", `thm:part2`(b): `thm:lk-main`(c1) at `η`, `noisy_stab_eta_52f`, with the truth's natural norming, then
`jetLower_of_c1_52f`): `JetInfoLower` at the truth gives `JetInfoLower` of the family re-based at any `η ∈ H'`. -/
theorem jetInfoLower_rebase_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.JetInfoLower K x σ0sq) {η : P2Vec r} (hη : η ∈ P.H') : (P.rebase hη).JetInfoLower K x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  set Δ := P.natΔ K x σ0sq
  have hΔp := P.natΔ_pos K x σ0sq
  have hst := P.noisy_stab_eta_52f K x Δ hΔp σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hd hD hxD hK1 hΔ0 hnJ hnE hη
  set C := P.noisyCov K x Δ hΔp σ0sq hσ
  set Cη := (P.rebase hη).noisyCov K x Δ hΔp σ0sq hσ
  have hinfo1 : ∀ n a b, (C.toModel (P2Atoms.triv (q + 1) r K)).Γn n η a b =
      Δ n a * Δ n b * (P.rebase hη).rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C.isCovModel (P2Atoms.triv (q + 1) r K)).Γn_eq_info n η]
    show C.covData.info n η a b = _
    rw [← P.covData_rebase_info K x Δ hΔp σ0sq hσ hη n η]
    have h := Cη.covData_info (P2Atoms.triv (q + 1) r K) n a b
    rw [(P.rebase hη).noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r K) n] at h
    exact h
  have hinfo0 : ∀ n a b, (C.toModel (P2Atoms.triv (q + 1) r K)).Γn n
      (C.toModel (P2Atoms.triv (q + 1) r K)).η0 a b = Δ n a * Δ n b * P.rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C.isCovModel (P2Atoms.triv (q + 1) r K)).Γn_eq_info n _]
    have h := C.covData_info (P2Atoms.triv (q + 1) r K) n a b
    rw [P.noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r K) n] at h
    exact h
  have h3 : ∀ a b, Tendsto (fun n => Δ n a * Δ n b *
      ((P.rebase hη).rawInfo K x σ0sq n a b - P.rawInfo K x σ0sq n a b)) atTop (𝓝 0) := fun a b => by
    have h : Tendsto (fun n => (C.toModel (P2Atoms.triv (q + 1) r K)).Γn n η a b -
        (C.toModel (P2Atoms.triv (q + 1) r K)).Γn n (C.toModel (P2Atoms.triv (q + 1) r K)).η0 a b)
        atTop (𝓝 0) := by
      simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hst.1 a) b
    refine h.congr fun n => ?_
    rw [hinfo1, hinfo0]; ring
  obtain ⟨Cu, -, hCu⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  obtain ⟨cl, hcl, hlow⟩ := P.hinfo_of_jetInfoLower K x σ0sq hjet
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have h2 : ∃ Cu : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, (Δ n (Fin.castSucc j))⁻¹ ^ 2 ≤ Cu * P.Jε K n j := by
    refine ⟨Cu, ?_⟩
    filter_upwards [hCu, hlow, hJpos] with n h1 h2 h3 j
    have hI : 0 < P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) :=
      lt_of_lt_of_le (mul_pos hcl (h3 j)) (h2 j)
    rw [inv_pow, P.natΔ_sq K x σ0sq hI, inv_inv]
    exact h1 j
  exact jetLower_of_c1_52f (I := P.rawInfo K x σ0sq) (I' := (P.rebase hη).rawInfo K x σ0sq) (J := P.Jε K) hΔp hjet
    (Eventually.of_forall fun n j => ENNReal.toReal_nonneg) h2 h3

section AugInfo

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

/-- The slice point `ι(η₀,0)` lies in the augmented `H'`. -/
lemma augN_slice_mem : A.ι (P.η0, 0) ∈ (P.augN A hs).H' := by
  have := hs.δ_pos
  refine ⟨by rw [A.π₁_ι]; exact P.η0_mem, ?_⟩
  rw [A.π₂_ι]; exact ⟨by linarith, by linarith⟩

/-- **The augmented family re-based at the slice point `ι(η₀,0)` has the working family's information**. -/
lemma augN_rebase_rawInfo :
    ((P.augN A hs).rebase (P.augN_slice_mem A hs)).rawInfo K x σ0sq = P.rawInfo K x σ0sq := by
  have e1 : ∀ ω, ((P.augN A hs).rebase (P.augN_slice_mem A hs)).ℓ
      ((P.augN A hs).rebase (P.augN_slice_mem A hs)).θ0 ((P.augN A hs).rebase (P.augN_slice_mem A hs)).η0 ω =
      P.ℓ P.θ0 P.η0 ω := fun ω => P.augN_ℓ_slice A hs _ _ ω
  have e2 : ∀ ω, ((P.augN A hs).rebase (P.augN_slice_mem A hs)).Dℓ
      ((P.augN A hs).rebase (P.augN_slice_mem A hs)).θ0 ((P.augN A hs).rebase (P.augN_slice_mem A hs)).η0 ω =
      P.Dℓ P.θ0 P.η0 ω := fun ω => by
    show P.Dℓ P.θ0 (A.π₁ (A.ι (P.η0, 0))) ω = _
    rw [A.π₁_ι]
  funext n
  simp only [rawInfo, S0, rawDS, rawDF, e1, e2]

include hσ in
/-- **`ass:infoeps` (jet part) at the truth of the model `ϑ ↦ f_{ϑ,η₀}(1+h*)`, from the working family's at its truth**
(`supp/semipar.tex`, "Assumption ass:infoeps at the truth, with measurement error"): `thm:lk-main`(c1) for the
augmented family based at the slice point `ι(η₀,0)` (`noisy_stab_eta_52f`), with the working family's natural
norming, gives `ΔₐΔ_b(I⋆ - I)_{ab} → 0`, hence the jet lower bound for `I⋆` (`jetLower_of_c1_52f`). -/
theorem augN_jetInfoLower_of_c1_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.JetInfoLower K x σ0sq) : (P.augN A hs).JetInfoLower K x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set PA := P.augN A hs
  set P' := PA.rebase (P.augN_slice_mem A hs)
  have hraw : P'.rawInfo K x σ0sq = P.rawInfo K x σ0sq := P.augN_rebase_rawInfo K x σ0sq A hs
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  set Δ := P.natΔ K x σ0sq
  have hΔp := P.natΔ_pos K x σ0sq
  have hst := P'.noisy_stab_eta_52f K x Δ hΔp σ0sq hσ (P2Atoms.triv (q + 1) r' K) hU hd hD hxD hK1 hΔ0 hnJ hnE
    (η := PA.η0) PA.η0_mem
  have hc1 := hst.1
  set C' := P'.noisyCov K x Δ hΔp σ0sq hσ
  set CA := PA.noisyCov K x Δ hΔp σ0sq hσ
  have hinfo1 : ∀ n a b, (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b =
      Δ n a * Δ n b * PA.rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C'.isCovModel (P2Atoms.triv (q + 1) r' K)).Γn_eq_info n PA.η0]
    show C'.covData.info n PA.η0 a b = _
    rw [PA.covData_rebase_info K x Δ hΔp σ0sq hσ (P.augN_slice_mem A hs) n PA.η0]
    have h := CA.covData_info (P2Atoms.triv (q + 1) r' K) n a b
    rw [PA.noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r' K) n] at h
    exact h
  have hinfo0 : ∀ n a b, (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n
      (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b = Δ n a * Δ n b * P.rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C'.isCovModel (P2Atoms.triv (q + 1) r' K)).Γn_eq_info n _]
    have h := C'.covData_info (P2Atoms.triv (q + 1) r' K) n a b
    rw [P'.noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r' K) n, hraw] at h
    exact h
  have h3 : ∀ a b, Tendsto (fun n => Δ n a * Δ n b * (PA.rawInfo K x σ0sq n a b - P.rawInfo K x σ0sq n a b))
      atTop (𝓝 0) := fun a b => by
    have h : Tendsto (fun n => (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b -
        (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b)
        atTop (𝓝 0) := by
      simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc1 a) b
    refine h.congr fun n => ?_
    show (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b -
      (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b = _
    rw [hinfo1, hinfo0]; ring
  -- `Δₙₐ⁻² = I_{aa} ≤ C_uJ_a`
  obtain ⟨Cu, -, hCu⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  obtain ⟨cl, hcl, hlow⟩ := P.hinfo_of_jetInfoLower K x σ0sq hjet
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have h2 : ∃ Cu : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, (Δ n (Fin.castSucc j))⁻¹ ^ 2 ≤ Cu * P.Jε K n j := by
    refine ⟨Cu, ?_⟩
    filter_upwards [hCu, hlow, hJpos] with n h1 h2 h3 j
    have hI : 0 < P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) :=
      lt_of_lt_of_le (mul_pos hcl (h3 j)) (h2 j)
    rw [inv_pow, P.natΔ_sq K x σ0sq hI, inv_inv]
    exact h1 j
  exact jetLower_of_c1_52f (I := P.rawInfo K x σ0sq) (I' := PA.rawInfo K x σ0sq) (J := P.Jε K) hΔp hjet
    (Eventually.of_forall fun n j => ENNReal.toReal_nonneg) h2 h3

end AugInfo

end P1ScoreFamily

end

end MLEJets.Bridge
