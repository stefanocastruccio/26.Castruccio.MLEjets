import MLEJets.Bridge.NlRegularPerturb_55i
import MLEJets.Bridge.Part2PaperFLR_51m
import MLEJets.Bridge.NoisyInfoEpsNd_52v
import MLEJets.Bridge.ThmPart2BTruth_52f
import GaussianLean.Traces.DesignInfoMeasurable

/-!
# `thm:part2`(a)(iii) with the smoothness known on locally regular designs, repeated locations allowed

Paper: `supp/part2.tex` l.204–218 (`ass:nlregular`, `prop:nlregular`). Review `review_part2_55g`, B3.

* **`AssNlRegularK_55i s D K x`** (`s = 2β₀`): the paper's `ass:nlregular`, locations counted with multiplicity.'s
  `AssNlRegular_55f β₀ β₊ D K x` is this with `s = 2β₀` plus the degree condition of `prop:nlbeta` (drop that conjunct).
* `rawInfo_continuous_55i`: at fixed `n` the information is a continuous function of the locations.
* **`jetInfoLower_locreg_55i`**: `vᵀIₙv ≥ cΣv_a²J^ε_{n,a}`. A design with repeats is approximated, at each `n`, by one with
  distinct locations whose information differs by at most `1/(n+1)` and which is regular with constants that do not depend
  on `n` (`nlRegularAt_perturb_55i`); the 51m theorem applies to that sequence.
* `infoEpsJet_of_jetInfoLower_55i`, **`infoEpsJet_locreg_55i`**: `ass:infoeps` on these designs (so clause (b) applies).
* **`part2_a_iii_locreg_55i`**: (a)(iii): every jet term alone, and with all other coordinates and `σ_ε²` estimated.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
open GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:nlregular`** (supp/part2.tex l.204–212), sample size `n = K_n`, `s = 2β₀`, locations counted with multiplicity
(no injectivity). `NlRegularAt` is (i)–(ii). -/
def AssNlRegularK_55i (s : ℝ) (D : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (∀ n j, x n j ∈ D) ∧
  ∃ m : ℕ, max d 1 ≤ m ∧ s < 2 * (m : ℝ) + 2 + d ∧ 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s ∧
  ∃ K₁ : Set E, IsCompact K₁ ∧ K₁ ⊆ interior D ∧ (interior K₁).Nonempty ∧
  ∃ rr : ℕ → ℝ, Tendsto rr atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ᶠ n in atTop, NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁

variable {σ0sq : ℝ}

/-- The information as a function of the locations of `k` data. -/
def infoAt_55i (σ0sq : ℝ) {k : ℕ} (y : Fin k → E) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  P.rawInfo (fun _ => k) (fun _ => y) σ0sq 0

lemma rawInfo_eq_infoAt_55i (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (n : ℕ) :
    P.rawInfo K x σ0sq n = P.infoAt_55i σ0sq (x n) := rfl

theorem rawInfo_continuous_55i (hσ : 0 < σ0sq) (k : ℕ) (a b : Fin (q + 1)) :
    Continuous fun y : Fin k → E => P.infoAt_55i σ0sq y a b := by
  have hS : Continuous fun y : Fin k → E => P.S0 (fun _ => k) (fun _ => y) σ0sq 0 :=
    (continuous_specCov (P.integrable_exp P.θ0 P.η0)).add continuous_const
  have hdS : ∀ c, Continuous fun y : Fin k → E => P.rawDS (fun _ => k) (fun _ => y) 0 c := fun c =>
    (continuous_specCov (P.rawDF_integrable c)).add continuous_const
  have hinv : Continuous fun y : Fin k → E => (P.S0 (fun _ => k) (fun _ => y) σ0sq 0)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hdet : (P.S0 (fun _ => k) (fun _ => y) σ0sq 0).det ≠ 0 :=
      (P.S0_posDef (fun _ => k) (fun _ => y) σ0sq hσ 0).det_pos.ne'
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hS.matrix_det.continuousAt.inv₀ hdet).smul hS.matrix_adjugate.continuousAt
  exact ((((hinv.matrix_mul (hdS a)).matrix_mul hinv).matrix_mul (hdS b)).matrix_trace).div_const 2

/-- The Gram form changes by at most `(q+1)·δ·|v|²` when every entry changes by at most `δ`. -/
lemma quad_close_55i {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a b, |A a b - B a b| ≤ δ)
    (v : Fin p → ℝ) : v ⬝ᵥ (A *ᵥ v) - p * δ * ∑ a, v a ^ 2 ≤ v ⬝ᵥ (B *ᵥ v) := by
  have e : v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (B *ᵥ v) = ∑ a, ∑ b, v a * (A a b - B a b) * v b := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hb : ∑ a, ∑ b, v a * (A a b - B a b) * v b ≤ ∑ a, ∑ b, δ * ((v a ^ 2 + v b ^ 2) / 2) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 : |v a| * |v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
    calc v a * (A a b - B a b) * v b ≤ |v a * (A a b - B a b) * v b| := le_abs_self _
      _ = |A a b - B a b| * (|v a| * |v b|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ δ * ((v a ^ 2 + v b ^ 2) / 2) := mul_le_mul (h a b) h1 (by positivity) hδ
  have hs : ∑ a : Fin p, ∑ b : Fin p, δ * ((v a ^ 2 + v b ^ 2) / 2) = p * δ * ∑ a, v a ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- `vᵀIv ≥ (c/q)Σv_a²J_a` from the efficient information about each coordinate. -/
lemma jetInfoLower_of_eff_55i (hσ : 0 < σ0sq) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) : P.JetInfoLower K x σ0sq := by
  obtain ⟨c, hc, h⟩ := h
  have hq : (0 : ℝ) < q + 1 := by positivity
  refine ⟨c / (q + 1), by positivity, ?_⟩
  filter_upwards [h] with n hn v hv
  set Q := v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v)
  have hQ0 : 0 ≤ Q := P.rawInfo_quad_nonneg K x σ0sq hσ n v
  have hone : ∀ j : Fin q, v (Fin.castSucc j) ^ 2 * (c * P.Jε K n j) ≤ Q := fun j => by
    by_cases h0 : v (Fin.castSucc j) = 0
    · rw [h0]; simpa using hQ0
    · set t := v (Fin.castSucc j)
      have hbdd : BddBelow (Set.range fun w : {w : Fin (q + 1) → ℝ // w (Fin.castSucc j) = 1} =>
          w.1 ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ w.1)) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact P.rawInfo_quad_nonneg K x σ0sq hσ n w.1⟩
      have h1 := ciInf_le hbdd ⟨t⁻¹ • v, by simp [t, h0]⟩
      have h2 : (t⁻¹ • v) ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ (t⁻¹ • v)) = t⁻¹ ^ 2 * Q := by
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have h3 := (hn j).trans (h1.trans (le_of_eq h2))
      calc t ^ 2 * (c * P.Jε K n j) ≤ t ^ 2 * (t⁻¹ ^ 2 * Q) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = Q := by field_simp
  have hsum : ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) =
      ∑ j : Fin q, v (Fin.castSucc j) ^ 2 * P.Jε K n j := by
    rw [Fin.sum_univ_castSucc]; simp [hv]
  rw [hsum]
  have h4 : ∑ j : Fin q, v (Fin.castSucc j) ^ 2 * (c * P.Jε K n j) ≤ q * Q := by
    refine (Finset.sum_le_sum fun j _ => hone j).trans (le_of_eq ?_)
    simp
  have h5 : c * ∑ j : Fin q, v (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ q * Q := by
    rw [Finset.mul_sum]; refine le_trans (le_of_eq ?_) h4
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hq]
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **`vᵀIₙv ≥ cΣv_a²J^ε_{n,a}` on `ass:nlregular` designs**, repeated locations allowed. -/
theorem jetInfoLower_locreg_55i (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (hQ : AssNlRegularK_55i P.s D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    P.JetInfoLower K x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hxD, m, hmd, hsm, ham, K₁, hK₁c, hK₁D, hK₁i, rr, hrr0, hrate, c₁, C₁, hc₁, hcC, hreg⟩ := hQ
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hc₁ hcC
  set c₂ := pertC_55i d m c₁ C₁
  have hc₂ : 0 < c₂ := pertC_pos_55i hc₁ hC₁
  -- the approximating designs
  have hex : ∀ n, ∃ y : Fin (K n) → E, Function.Injective y ∧ (∀ j, dist (y j) (x n j) < 1) ∧
      (∀ a b, |P.infoAt_55i σ0sq y a b - P.infoAt_55i σ0sq (x n) a b| ≤ 1 / ((n : ℝ) + 1)) ∧
      (NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁ →
        NlRegularAt m y ((K n : ℕ) : ℝ) (2 * rr n) c₂ (C₁ * 3 ^ d) K₁) := by
    intro n
    obtain ⟨p, hp, hpi⟩ := exists_injective_path_55i hd (x n)
    have h1 : ∀ᶠ y in 𝓝 (x n), ∀ j, dist (y j) (x n j) < 1 := by
      filter_upwards [Metric.ball_mem_nhds (x n) one_pos] with y hy j
      exact lt_of_le_of_lt (dist_le_pi_dist y (x n) j) hy
    have h2 : ∀ᶠ y in 𝓝 (x n), ∀ a b, |P.infoAt_55i σ0sq y a b - P.infoAt_55i σ0sq (x n) a b| ≤ 1 / ((n : ℝ) + 1) := by
      refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      filter_upwards [(P.rawInfo_continuous_55i hσ (K n) a b).continuousAt.eventually (Metric.ball_mem_nhds _ hpos)]
        with y hy
      rw [← Real.dist_eq]; exact (Metric.mem_ball.1 hy).le
    have h3 : ∀ᶠ y in 𝓝 (x n), NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁ →
        NlRegularAt m y ((K n : ℕ) : ℝ) (2 * rr n) c₂ (C₁ * 3 ^ d) K₁ := by
      by_cases hr : NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁
      · exact (nlRegularAt_perturb_55i hc₁ hC₁ hr).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hr
    obtain ⟨s, hs, hsi⟩ := ((hp.eventually (h1.and (h2.and h3))).and hpi).exists
    exact ⟨p s, hsi, hs.1, hs.2.1, hs.2.2⟩
  choose y hyi hyD hyI hyR using hex
  -- a radius that is positive for every `n`
  set r' : ℕ → ℝ := fun n => if 0 < rr n then 2 * rr n else 1 / ((n : ℝ) + 1)
  have hrpos : ∀ᶠ n in atTop, 0 < rr n := hreg.mono fun n h => h.2.1
  have hr'e : ∀ᶠ n in atTop, r' n = 2 * rr n := hrpos.mono fun n h => by simp only [r', if_pos h]
  have hD' : Bornology.IsBounded (Metric.thickening 1 D) := hD.thickening
  have hDD' : D ⊆ Metric.thickening 1 D := Metric.self_subset_thickening one_pos D
  have hKR := hK
  have hdes : NlRegularDesign P.s (Metric.thickening 1 D) K y := by
    refine ⟨fun n j => Metric.mem_thickening_iff.2 ⟨x n j, hxD n j, hyD n j⟩, hyi, m, le_trans (le_max_left _ _) hmd, hsm,
      ham, K₁, hK₁c, hK₁D.trans (interior_mono hDD'), hK₁i, r', fun n => ?_, ?_, fun δ hδ => ?_, min c₂ (C₁ * 3 ^ d),
      C₁ * 3 ^ d, lt_min hc₂ (by positivity), min_le_right _ _, ?_⟩
    · simp only [r']; split_ifs with h
      · positivity
      · positivity
    · refine Tendsto.congr' (hr'e.mono fun n h => h.symm) ?_
      simpa using hrr0.const_mul 2
    · have h2 := (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hKR
      filter_upwards [hr'e, hrate (δ / 2) (by positivity), h2.eventually_ge_atTop 2, hKR.eventually_ge_atTop 1]
        with n h1 h3 h4 h5
      have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
      rw [h1]
      calc 2 * rr n ≤ ((K n : ℕ) : ℝ) ^ (δ / 2) * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ / 2) :=
            (mul_le_mul_of_nonneg_left h3 zero_le_two).trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le _))
        _ = _ := by rw [← Real.rpow_add h0]; congr 1; ring
    · filter_upwards [hreg, hr'e] with n h1 h2
      rw [h2]
      obtain ⟨g1, g2, g3, g4, g5⟩ := hyR n h1
      refine ⟨g1, g2, fun z hz => le_trans ?_ (g3 z hz), fun z hz w => le_trans ?_ (g4 z hz w), g5⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) g1.le) (by positivity)
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  -- the theorem of 51m for distinct locations
  have hDi : (interior (Metric.thickening 1 D)).Nonempty := hK₁i.mono (interior_subset.trans
    (hK₁D.trans (interior_mono hDD')))
  have hvol : 0 < (volume (closure (Metric.thickening 1 D))).toReal := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) hD'.closure.measure_lt_top.ne
    exact lt_of_lt_of_le (isOpen_interior.measure_pos volume hDi) (measure_mono (interior_subset.trans subset_closure))
  have hL := P.jetInfoLower_of_eff_55i hσ
    ((P.part2_paper_F_LR_51m hσ hU hd hγd hnd hD' hvol).1 K y hdes hK).2.1
  -- transfer
  obtain ⟨c, hc, hLn⟩ := hL
  refine ⟨c / 2, by positivity, ?_⟩
  have hJ1 : ∀ᶠ n in atTop, ∀ j : Fin q, 1 ≤ P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_ge_atTop 1
  have hsmall : ∀ᶠ n : ℕ in atTop, ((q + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) ≤ c / 2 := by
    have : Tendsto (fun n : ℕ => ((q + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((q + 1 : ℕ) : ℝ)
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hLn, hJ1, hsmall] with n h1 h2 h3 v hv
  have h4 := quad_close_55i (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) (hyI n) v
  have h5 := h1 v hv
  rw [P.rawInfo_eq_infoAt_55i] at h5 ⊢
  set T := ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ)
  have h6 : ∑ a, v a ^ 2 ≤ T := by
    refine Finset.sum_le_sum fun a _ => ?_
    induction a using Fin.lastCases with
    | last => simp [hv]
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      exact le_mul_of_one_le_right (sq_nonneg _) (h2 j)
  have h7 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h8 : ((q + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) * ∑ a, v a ^ 2 ≤ c / 2 * T :=
    (mul_le_mul_of_nonneg_right h3 h7).trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  linarith

/-- `ass:infoeps` in the paper's form from the lower bound on the jet span, every design in a bounded set. -/
theorem infoEpsJet_of_jetInfoLower_55i (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hD : Bornology.IsBounded D) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq) :
    P.InfoEpsJet K x σ0sq := by
  refine ⟨P.hinfo_of_jetInfoLower K x σ0sq hjet, ?_⟩
  obtain ⟨c, C, hc, hev⟩ := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem
    (P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hjet P.η0_mem)
  refine ⟨c, hc, hev.mono fun n hn u => ?_⟩
  set I := P.rawInfo K x σ0sq n with hI
  have hΓ : (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n P.η0 =
      diagonal (P.natΔ K x σ0sq n) * I * diagonal (P.natΔ K x σ0sq n) := by
    ext a b
    have h1 := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData_info (P2Atoms.triv (q + 1) r K) n a b
    rw [P.noisy_info_eq K x σ0sq hσ (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) (P2Atoms.triv (q + 1) r K) n] at h1
    rw [mul_diagonal, diagonal_mul]
    refine h1.trans ?_
    show P.natΔ K x σ0sq n a * P.natΔ K x σ0sq n b * I a b = P.natΔ K x σ0sq n a * I a b * P.natΔ K x σ0sq n b
    ring
  have hpos : ∀ a, 0 < I a a := by
    intro a
    have h := (hn (Pi.single a 1)).1
    simp only [LK.quad, hΓ] at h
    have e2 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
        ((diagonal (P.natΔ K x σ0sq n) * I * diagonal (P.natΔ K x σ0sq n)) *ᵥ Pi.single a 1) =
          P.natΔ K x σ0sq n a * I a a * P.natΔ K x σ0sq n a := by
      simp [mulVec_single, diagonal_mul, mul_diagonal]
    have e1 : (Pi.single a (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
    rw [e1, e2] at h
    by_contra hle
    push Not at hle
    have hΔa := P.natΔ_pos K x σ0sq n a
    have : P.natΔ K x σ0sq n a * I a a * P.natΔ K x σ0sq n a ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hΔa.le hle
      nlinarith
    linarith
  have hδ : (fun a => 1 / Real.sqrt (I a a)) = P.natΔ K x σ0sq n := by
    funext a
    have h' : 0 < P.rawInfo K x σ0sq n a a := hpos a
    simp only [natΔ, h', ite_true, one_div, hI]
  have h := (hn u).1
  simp only [LK.quad, hΓ] at h
  rw [← hδ] at h
  exact h

/-- **`ass:infoeps` with the smoothness known on `ass:nlregular` designs**, repeated locations allowed. -/
theorem infoEpsJet_locreg_55i (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E}
    (hQ : AssNlRegularK_55i P.s D K x) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    P.InfoEpsJet K x σ0sq :=
  P.infoEpsJet_of_jetInfoLower_55i hσ hU hd hγd hD hQ.1 hK (P.jetInfoLower_locreg_55i hσ hU hd hγd hnd hD hQ hK)

/-- The efficient information with everything else estimated is at least `c` times the information, under `ass:infoeps`. -/
theorem effInfo_of_infoEpsJet_55i {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (h : P.InfoEpsJet K x σ0sq)
    (hpos : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < P.Jε K n j) (hee : ∀ᶠ n in atTop, 0 < P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q, c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j) := by
  obtain ⟨⟨c1, hc1, h1⟩, c2, hc2, h2⟩ := h
  refine ⟨c2 * c1, by positivity, ?_⟩
  filter_upwards [h1, h2, hpos, hee] with n g1 g2 g3 g4 j
  set I := P.rawInfo K x σ0sq n
  have hI : ∀ a, 0 < I a a := fun a => by
    induction a using Fin.lastCases with
    | last => exact g4
    | cast i => exact lt_of_lt_of_le (mul_pos hc1 (g3 i)) (g1 i)
  have : Nonempty {w : Fin (q + 1) → ℝ // w (Fin.castSucc j) = 1} := ⟨⟨Pi.single (Fin.castSucc j) 1, by simp⟩⟩
  refine le_ciInf fun w => ?_
  have h3 := g2 fun a => Real.sqrt (I a a) * w.1 a
  have e : (fun a => Real.sqrt (I a a) * w.1 a) ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt (I a a)) * I *
      diagonal (fun a => 1 / Real.sqrt (I a a))) *ᵥ fun a => Real.sqrt (I a a) * w.1 a) = w.1 ⬝ᵥ (I *ᵥ w.1) := by
    have hs : ∀ a, Real.sqrt (I a a) ≠ 0 := fun a => (Real.sqrt_pos.2 (hI a)).ne'
    simp only [dotProduct, mulVec, mul_diagonal, diagonal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := hs a; have := hs b
    field_simp
  rw [e] at h3
  refine le_trans ?_ h3
  have h4 : I (Fin.castSucc j) (Fin.castSucc j) ≤
      (fun a => Real.sqrt (I a a) * w.1 a) ⬝ᵥ fun a => Real.sqrt (I a a) * w.1 a := by
    have h5 := Finset.single_le_sum (f := fun a => Real.sqrt (I a a) * w.1 a * (Real.sqrt (I a a) * w.1 a))
      (fun a _ => mul_self_nonneg _) (Finset.mem_univ (Fin.castSucc j))
    refine le_trans (le_of_eq ?_) h5
    simp only [w.2, mul_one]
    exact (Real.mul_self_sqrt (hI _).le).symm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((g1 j).trans h4) hc2.le

/-- **`thm:part2`(a)(iii), smoothness known, on `ass:nlregular` designs** (`prop:nlregular`), locations counted with
multiplicity: the information about every jet term, alone and with all other coordinates and `σ_ε²` estimated, is as
large as the model allows (`J^ε_{n,j} = ∫_{|ω|≤n^{1/(2β)}}w_{γ_j}²`), at the boundary order at least `c log n`; and
`ass:infoeps` holds, so that clause (b) applies. -/
theorem part2_a_iii_locreg_55i (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) :
    ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), AssNlRegularK_55i P.s D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J)) ∧
      P.InfoEpsJet K x σ0sq := by
  intro K x hQ hK
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hIE := P.infoEpsJet_locreg_55i hσ hU hd hγd hnd hD hQ hK
  have hpos : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hee : ∀ᶠ n in atTop, 0 < P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    have h1 := P.rawInfo_ee_tendsto K x σ0sq hσ hD hQ.1 hK
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hK.eventually_gt_atTop 0] with n hn h0
    have h2 : (0 : ℝ) < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    exact (div_pos_iff_of_pos_right h2).1 hn
  obtain ⟨c, hc, hE⟩ := P.effInfo_of_infoEpsJet_55i hIE hpos hee
  refine ⟨hIE.1, ⟨c, hc, hE⟩, ?_, hIE⟩
  have hs0 : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  have hcl : 0 < cLogCrit d := cLogCrit_pos (by omega)
  refine ⟨c * (cLogCrit d * P.s⁻¹), by positivity, ?_⟩
  filter_upwards [hE, hK.eventually_ge_atTop 1] with n hn h1 J hJ
  refine le_trans ?_ (hn J)
  have h2 := P.Jε_ge_log K (by omega) J hJ n h1
  calc _ = c * (cLogCrit d * (P.s⁻¹ * Real.log ((K n : ℕ) : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le

end MLEJets.Bridge.P1ScoreFamily
end
