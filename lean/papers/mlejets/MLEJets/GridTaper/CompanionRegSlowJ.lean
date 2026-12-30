import MLEJets.GridTaper.CompanionSmoothJ
/-!
# Companion `thm:grid`(a), `J ≥ 1`: slow variation of the regressors (`RegSlow`) from the smoothing lemma
(companion paper: `appendix.tex`, Section `app:grid`, "Regressors and remainder": `a^h_j(k) = |k|^{-γ_j}g_j(hk) +
o(|k|^{-γ_j})`, and the continuity of `g_j` on `{0 < |u| ≤ cπ}`)

* `gDir_rel_cont`: `g_j` is uniformly continuous in the relative sense: `|g_j(u) - g_j(v)| ≤ ε` for
  `|u - v| ≤ τ|u|` on `{0 < |u| ≤ cπ}` (the directions are close, and `|u|^{s}Ψ(u)` is uniformly continuous on the
  closed ball);
* **`GridModelPaper.regSlow`**: the field `reg_slow` of `GridRegJ`, from `a_smooth`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- The numerators of `g_j` are relatively uniformly continuous on `{0 < |u| ≤ cπ}`. -/
lemma gNum_rel_cont (j : Fin (J + 1)) : ∀ ε > 0, ∃ τ > 0, ∀ u ∈ puncBall d (D.c * π), ∀ v ∈ puncBall d (D.c * π),
    ‖v - u‖ ≤ τ * ‖u‖ → |gNum e β γ j u - gNum e β γ j v| ≤ ε := by
  intro ε hε
  have H := M.gcHyp
  have hsub : puncBall d (D.c * π) ⊆ closedBall 0 (D.c * π) := Set.sdiff_subset
  obtain ⟨τ1, hτ1, hu1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_sphere (0 : Freq d) 1).uniformContinuousOn_of_continuous (H.e_cont j)) (ε / 2) (by positivity)
  have hφ : ContinuousOn (fun u : Freq d => ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u)
      (closedBall 0 (D.c * π)) :=
    (continuous_norm.continuousOn.rpow_const fun _ _ => Or.inr (by linarith [H.beta_pos, H.gamma_nonneg j])).mul
      (H.continuousOn_alias j _ (H.s_gt j))
  obtain ⟨τ2, hτ2, hu2⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Freq d) (D.c * π)).uniformContinuousOn_of_continuous hφ) (ε / 2) (by positivity)
  have hr := H.r_pos
  set τ := min (τ1 / 4) (τ2 / (2 * (D.c * π)))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ, hτ, fun u hu v hv huv => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  obtain ⟨hv0, -⟩ := mem_of_punc hv
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hdir : dist (‖v‖⁻¹ • v) (‖u‖⁻¹ • u) < τ1 := by
    rw [dist_eq_norm]
    have h1 := norm_normalize_sub_le (ω := u) (ζ := v - u) hu0 (by simpa using hv0)
    rw [add_sub_cancel] at h1
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ hun]
    have : τ ≤ τ1 / 4 := min_le_left _ _
    nlinarith
  have hd2 : dist v u < τ2 := by
    rw [dist_eq_norm]
    have : τ ≤ τ2 / (2 * (D.c * π)) := min_le_right _ _
    have h2 : τ * ‖u‖ ≤ τ2 / (2 * (D.c * π)) * (D.c * π) := mul_le_mul this hur hun.le (by positivity)
    have h3 : τ2 / (2 * (D.c * π)) * (D.c * π) = τ2 / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hr.ne']
    linarith
  have a1 := hu1 _ (normalize_mem_sphere hv0) _ (normalize_mem_sphere hu0) hdir
  have a2 := hu2 _ (hsub hv) _ (hsub hu) hd2
  rw [Real.dist_eq] at a1 a2
  unfold gNum
  rw [show e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u -
      (e j (‖v‖⁻¹ • v) + ‖v‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) v) =
      -((e j (‖v‖⁻¹ • v) - e j (‖u‖⁻¹ • u)) +
        (‖v‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) v -
          ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u)) by ring, abs_neg]
  linarith [abs_add_le (e j (‖v‖⁻¹ • v) - e j (‖u‖⁻¹ • u))
    (‖v‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) v - ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u)]

/-- `g_j` is relatively uniformly continuous on `{0 < |u| ≤ cπ}`. -/
theorem gDir_rel_cont (j : Fin (J + 1)) : ∀ ε > 0, ∃ τ > 0, ∀ u ∈ puncBall d (D.c * π),
    ∀ v ∈ puncBall d (D.c * π), ‖v - u‖ ≤ τ * ‖u‖ → |gDir e β γ j u - gDir e β γ j v| ≤ ε := by
  intro ε hε
  obtain ⟨m, hm, hden⟩ := M.gcHyp.exists_den_lb
  obtain ⟨G, hG0, hG⟩ := M.gNum_bdd j
  have hden' : ∀ u ∈ puncBall d (D.c * π), m ≤ gNum e β γ 0 u := fun u hu => by
    have := hden u hu; simpa [gNum, M.gamma_zero] using this
  set ε1 := ε * m ^ 2 / (m + G + 1)
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨τj, hτj, Hj⟩ := M.gNum_rel_cont j ε1 hε1
  obtain ⟨τ0, hτ0, H0⟩ := M.gNum_rel_cont 0 ε1 hε1
  refine ⟨min τj τ0, lt_min hτj hτ0, fun u hu v hv huv => ?_⟩
  have aj := Hj u hu v hv (huv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  have a0 := H0 u hu v hv (huv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
  rw [gDir_eq_div M.gamma_zero, gDir_eq_div M.gamma_zero]
  set Nu := gNum e β γ j u
  set Nv := gNum e β γ j v
  set Du := gNum e β γ 0 u
  set Dv := gNum e β γ 0 v
  have hDu : m ≤ Du := hden' u hu
  have hDv : m ≤ Dv := hden' v hv
  have hDu0 : 0 < Du := hm.trans_le hDu
  have hDv0 : 0 < Dv := hm.trans_le hDv
  have hNv : |Nv| ≤ G := hG v hv
  have e1 : Nu / Du - Nv / Dv = ((Nu - Nv) * Dv + Nv * (Dv - Du)) / (Du * Dv) := by field_simp; ring
  rw [e1, abs_div, abs_of_pos (mul_pos hDu0 hDv0), div_le_iff₀ (mul_pos hDu0 hDv0)]
  have hmm : m * m ≤ Du * Dv := mul_le_mul hDu hDv hm.le hDu0.le
  have hnum : |(Nu - Nv) * Dv + Nv * (Dv - Du)| ≤ ε1 * Dv + G * ε1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hDv0]; exact mul_le_mul_of_nonneg_right aj hDv0.le
    · rw [abs_mul, abs_sub_comm]; exact mul_le_mul hNv a0 (abs_nonneg _) hG0
  -- `ε1 Dv + Gε1 ≤ ε Du Dv`
  have key : ε1 * Dv + G * ε1 ≤ ε * (Du * Dv) := by
    have h1 : ε1 * (m + G + 1) = ε * m ^ 2 := by simp only [ε1]; field_simp
    -- `ε1 Dv ≤ ε1 Dv (m+G+1)/m · ...`; use `Dv ≥ m`, `Du ≥ m`
    have h2 : ε1 * Dv + G * ε1 ≤ ε1 * (m + G + 1) * Dv / m := by
      rw [le_div_iff₀ hm]
      nlinarith [mul_le_mul_of_nonneg_left hDv (by positivity : (0 : ℝ) ≤ G * ε1)]
    have h3 : ε1 * (m + G + 1) * Dv / m = ε * m * Dv := by rw [h1]; field_simp
    have h4 : ε * m * Dv ≤ ε * (Du * Dv) := by
      have := mul_le_mul_of_nonneg_right hDu hDv0.le
      nlinarith
    linarith
  linarith

/-- **`RegSlow` from the smoothing lemma**: `|a^h_j(k) - a^h_j(ℓ)| ≤ ε|k|^{-γ_j}` for `|ℓ - k| ≤ r`, `|k| ≥ ρ`. -/
theorem regSlow : RegSlow D γ := by
  intro j ε hε r
  have hγ := M.gamma_nonneg j
  obtain ⟨G, hG0, hG⟩ := M.gcHyp.gDir_bdd j
  set K := (2 : ℝ) ^ γ j
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) hγ
  set ε1 := ε / (2 + 2 * K + G)
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨ρ1, h1, hh1, H1⟩ := M.a_smooth j ε1 hε1
  obtain ⟨τ, hτ, Hτ⟩ := M.gDir_rel_cont j ε1 hε1
  obtain ⟨ρ2, hρ2, H2⟩ := jet_slow (e := fun _ => (1 : ℝ)) continuousOn_const (γ j) (le_max_right r 0) hε1
  refine ⟨max (max ρ1 ρ2) (max (2 * max r 0 + 1) (max r 0 / τ + 1)) + ρ1 + |ρ1|, h1, hh1,
    fun N hN k hk l hl hkρ hlk => ?_⟩
  set k' := freqPt D.L k
  set l' := freqPt D.L l
  set R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hρ1a : 0 ≤ ρ1 + |ρ1| := by linarith [neg_abs_le ρ1]
  have hkρ' : max (max ρ1 ρ2) (max (2 * R + 1) (R / τ + 1)) ≤ ‖k'‖ := by linarith
  have hk1 : ρ1 ≤ ‖k'‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hkρ')
  have hk2 : ρ2 ≤ ‖k'‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hkρ')
  have hk3 : 2 * R + 1 ≤ ‖k'‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hkρ')
  have hk4 : R / τ + 1 ≤ ‖k'‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hkρ')
  have hk0 : 0 < ‖k'‖ := by linarith
  have hlk' : ‖l' - k'‖ ≤ R := by
    rw [CompanionLoc.latticePt_sub']; exact hlk.trans (le_max_left _ _)
  have hl2 : ‖k'‖ / 2 ≤ ‖l'‖ := by
    have := norm_sub_norm_le k' (k' - l'); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
  have hl1 : ρ1 ≤ ‖l'‖ := by
    -- `|l| ≥ |k| - R ≥ ρ1` since the threshold contains `ρ1 + |ρ1| + R`
    have := norm_sub_norm_le k' (k' - l'); rw [sub_sub_cancel, norm_sub_rev] at this
    have hmax : 2 * R + 1 ≤ max (max ρ1 ρ2) (max (2 * R + 1) (R / τ + 1)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith [le_abs_self ρ1]
  have hl0 : 0 < ‖l'‖ := by linarith
  have hh := M.design.h_pos N
  have hpunc : ∀ q ∈ D.K N, D.h N • freqPt D.L q ∈ puncBall d (D.c * π) := by
    intro q hq
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hh.le]
      have := M.norm_freq_le hq
      rwa [le_div_iff₀ hh, mul_comm] at this
    · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hh.ne', norm_pos_iff.1 (M.norm_freq_pos hq)⟩
  have ak := H1 N hN k hk hk1
  have al := H1 N hN l hl hl1
  -- the directions of `hk`, `hl` are close
  have hg : |gDir e β γ j (D.h N • k') - gDir e β γ j (D.h N • l')| ≤ ε1 := by
    refine Hτ _ (hpunc k hk) _ (hpunc l hl) ?_
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hh.le]
    have : R ≤ τ * ‖k'‖ := by
      have := (div_le_iff₀ hτ).1 (by linarith : R / τ ≤ ‖k'‖); linarith
    nlinarith
  have hgl : |gDir e β γ j (D.h N • l')| ≤ G := hG _ (hpunc l hl)
  -- the powers
  have hpow : |‖l'‖ ^ (-γ j) - ‖k'‖ ^ (-γ j)| ≤ ε1 * ‖k'‖ ^ (-γ j) := by
    have := H2 k' (l' - k') hk2 hlk'
    simpa [jetTerm, add_sub_cancel] using this
  have hlpow : ‖l'‖ ^ (-γ j) ≤ K * ‖k'‖ ^ (-γ j) := by
    have h1 : ‖l'‖ ^ (-γ j) ≤ (‖k'‖ / 2) ^ (-γ j) := Real.rpow_le_rpow_of_nonpos (by positivity) hl2 (by linarith)
    rw [Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm] at h1
    exact h1
  have hX : 0 ≤ ‖k'‖ ^ (-γ j) := Real.rpow_nonneg hk0.le _
  have e1 : D.a N k j - D.a N l j =
      (D.a N k j - ‖k'‖ ^ (-γ j) * gDir e β γ j (D.h N • k')) -
      (D.a N l j - ‖l'‖ ^ (-γ j) * gDir e β γ j (D.h N • l')) +
      ‖k'‖ ^ (-γ j) * (gDir e β γ j (D.h N • k') - gDir e β γ j (D.h N • l')) -
      (‖l'‖ ^ (-γ j) - ‖k'‖ ^ (-γ j)) * gDir e β γ j (D.h N • l') := by ring
  rw [e1]
  have t3 : |‖k'‖ ^ (-γ j) * (gDir e β γ j (D.h N • k') - gDir e β γ j (D.h N • l'))| ≤ ‖k'‖ ^ (-γ j) * ε1 := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hg hX
  have t4 : |(‖l'‖ ^ (-γ j) - ‖k'‖ ^ (-γ j)) * gDir e β γ j (D.h N • l')| ≤ ε1 * ‖k'‖ ^ (-γ j) * G := by
    rw [abs_mul]; exact mul_le_mul hpow hgl (abs_nonneg _) (by positivity)
  have t2 : |D.a N l j - ‖l'‖ ^ (-γ j) * gDir e β γ j (D.h N • l')| ≤ ε1 * (K * ‖k'‖ ^ (-γ j)) :=
    al.trans (mul_le_mul_of_nonneg_left hlpow hε1.le)
  have hsum : ε1 * ‖k'‖ ^ (-γ j) + ε1 * (K * ‖k'‖ ^ (-γ j)) + ‖k'‖ ^ (-γ j) * ε1 + ε1 * ‖k'‖ ^ (-γ j) * G ≤
      ε * ‖k'‖ ^ (-γ j) := by
    have : ε1 * (2 + K + G) ≤ ε := by
      simp only [ε1]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  calc _ ≤ |D.a N k j - ‖k'‖ ^ (-γ j) * gDir e β γ j (D.h N • k')| +
        |D.a N l j - ‖l'‖ ^ (-γ j) * gDir e β γ j (D.h N • l')| +
        |‖k'‖ ^ (-γ j) * (gDir e β γ j (D.h N • k') - gDir e β γ j (D.h N • l'))| +
        |(‖l'‖ ^ (-γ j) - ‖k'‖ ^ (-γ j)) * gDir e β γ j (D.h N • l')| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-- The smoothing lemma without the condition on `h`: on `𝒦_N`, `|k| ≥ cπ/h₁` forces `h_N ≤ h₁`. -/
theorem a_smooth_unif (j : Fin (J + 1)) : ∀ ε > 0, ∃ ρ : ℝ, ∀ N, ∀ k ∈ D.K N, ρ ≤ ‖freqPt D.L k‖ →
    |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤ ε * ‖freqPt D.L k‖ ^ (-γ j) := by
  intro ε hε
  obtain ⟨ρ, h1, hh1, H⟩ := M.a_smooth j ε hε
  refine ⟨max ρ (D.c * π / h1), fun N k hk hkρ => H N ?_ k hk ((le_max_left _ _).trans hkρ)⟩
  have hh := M.design.h_pos N
  have h2 : D.c * π / h1 ≤ D.c * π / D.h N := ((le_max_right _ _).trans hkρ).trans (M.norm_freq_le hk)
  have hc : 0 < D.c * π := M.gcHyp.r_pos
  rwa [div_le_div_iff_of_pos_left hc hh1 hh] at h2

/-- **The smoothing error as a cofinite-null envelope** (the error hypothesis of the library's Riemann sums
`cross_tendsto_ev`): there is `η → 0` along the cofinite filter with
`|a^h_j(k) - |k|^{-γ_j} g_j(hk)| ≤ |η(k)| |k|^{-γ_j}` for all `N` and `k ∈ 𝒦_N`. -/
theorem a_smooth_eta (j : Fin (J + 1)) : ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧
    ∀ N, ∀ k ∈ D.K N,
      |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤
        |η k| * ‖freqPt D.L k‖ ^ (-γ j) := by
  classical
  obtain ⟨C, hC⟩ := M.C1
  obtain ⟨G, hG0, hG⟩ := M.gcHyp.gDir_bdd j
  set B := |C| + G
  have hB : 0 ≤ B := by positivity
  have hpunc : ∀ N, ∀ q ∈ D.K N, D.h N • freqPt D.L q ∈ puncBall d (D.c * π) := by
    intro N q hq
    have hh := M.design.h_pos N
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hh.le]
      have := M.norm_freq_le hq
      rwa [le_div_iff₀ hh, mul_comm] at this
    · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hh.ne', norm_pos_iff.1 (M.norm_freq_pos hq)⟩
  -- the crude bound
  have hcrude : ∀ N, ∀ k ∈ D.K N,
      |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤ B * ‖freqPt D.L k‖ ^ (-γ j) := by
    intro N k hk
    have hX : 0 ≤ ‖freqPt D.L k‖ ^ (-γ j) := Real.rpow_nonneg (norm_nonneg _) _
    have h1 := hC N k hk j
    have h2 := hG _ (hpunc N k hk)
    calc _ ≤ |D.a N k j| + |‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| := abs_sub _ _
      _ ≤ |C| * ‖freqPt D.L k‖ ^ (-γ j) + ‖freqPt D.L k‖ ^ (-γ j) * G := by
          rw [abs_mul, abs_of_nonneg hX]
          exact add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX))
            (mul_le_mul_of_nonneg_left h2 hX)
      _ = B * ‖freqPt D.L k‖ ^ (-γ j) := by ring
  choose ρ hρ using fun n : ℕ => M.a_smooth_unif j (1 / ((n : ℝ) + 1)) (by positivity)
  set η : (Fin d → ℤ) → ℝ := fun m => ⨅ n : ℕ, (if ρ n ≤ ‖freqPt D.L m‖ then 1 / ((n : ℝ) + 1) else B)
  have hη0 : ∀ m : Fin d → ℤ, 0 ≤ η m := fun m => le_ciInf fun n => by
    show (0 : ℝ) ≤ ite _ _ _
    split_ifs <;> positivity
  have hbdd : ∀ m : Fin d → ℤ, BddBelow (Set.range fun n : ℕ => (if ρ n ≤ ‖freqPt D.L m‖ then 1 / ((n : ℝ) + 1) else B)) :=
    fun m => ⟨0, by rintro _ ⟨n, rfl⟩; show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> positivity⟩
  refine ⟨η, ?_, fun N k hk => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hfin : {m : Fin d → ℤ | ‖freqPt D.L m‖ < ρ n}.Finite :=
      (Finset.finite_toSet (box d ⌈ρ n / (2 * π / D.L)⌉₊)).subset fun m hm =>
        mem_box_of_norm_le (by have := M.design.L_pos; positivity) (le_of_lt hm)
    refine hfin.subset fun m hm => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hm ⊢
    by_contra hlt
    push Not at hlt
    apply hm
    show dist (η m) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη0 m)]
    calc η m ≤ (if ρ n ≤ ‖freqPt D.L m‖ then 1 / ((n : ℝ) + 1) else B) := ciInf_le (hbdd m) n
      _ = 1 / ((n : ℝ) + 1) := ite_eq_left hlt
      _ < ε := hn
  · rw [abs_of_nonneg (hη0 k)]
    have hX : 0 ≤ ‖freqPt D.L k‖ ^ (-γ j) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hX0 : ‖freqPt D.L k‖ ^ (-γ j) = 0
    · rw [hX0, mul_zero]
      have := hcrude N k hk; rwa [hX0, mul_zero] at this
    have hXp : 0 < ‖freqPt D.L k‖ ^ (-γ j) := lt_of_le_of_ne hX (Ne.symm hX0)
    rw [← div_le_iff₀ hXp]
    refine le_ciInf fun n => ?_
    rw [div_le_iff₀ hXp]
    split_ifs with h
    · exact hρ n N k hk h
    · exact hcrude N k hk

end Microergodic.GridModelPaper
