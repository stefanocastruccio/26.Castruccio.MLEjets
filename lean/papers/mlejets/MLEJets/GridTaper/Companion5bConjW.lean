import MLEJets.GridTaper.CompanionStep2J
/-!
# Step 2, completion and conjugate terms, for general weights

`step2_conj_w`, `step2_complete_w`: `step2_conj_J` and `step2_complete_J` with the weights `u_t` replaced by any
family `u_N` of bounded square mass whose square mass on the bad frequencies (a fixed ball and the boundary layer)
vanishes. The proofs are those of `step2_conj_J`, `step2_complete_J`.
-/

open MeasureTheory Filter Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **Step 2, completing the lattice, for general weights.** -/
theorem step2_complete_w (u : ℕ → (Fin d → ℤ) → ℝ) {W : ℝ}
    (hW : ∀ᶠ N in atTop, ∑ k ∈ D.K N, u N k ^ 2 ≤ W)
    (hbad : ∀ ρ r : ℝ, Tendsto (fun N => ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r), u N k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ D.K N, u N k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0) :=
  M.wavg_complete_tendsto (rhoTJ D) M.hasSum_rhoTJ (M.hloc_of_locSlow_J M.locSlow_gE_J)
    (fun N k => u N k ^ 2) (fun _ _ => sq_nonneg _) hW hbad

/-- **Step 2, the conjugate terms, for general weights.** -/
theorem step2_conj_w (u : ℕ → (Fin d → ℤ) → ℝ) {W : ℝ}
    (hW : ∀ᶠ N in atTop, ∑ k ∈ D.K N, u N k ^ 2 ≤ W)
    (hbad : ∀ ρ r : ℝ, Tendsto (fun N => ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r), u N k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |u N k| *
      |u N l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0) := by
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  have hd := M.d_pos
  set a := 2 * π / D.L with ha_def
  have ha : 0 < a := by positivity
  set Mx : ℝ := (d : ℝ) + 1 with hMx_def
  have hMx0 : 0 ≤ Mx := by positivity
  obtain ⟨C, hC, h0, hh0, hh01, H⟩ := M.loc_bound Mx hMx0
  set q : (Fin d → ℤ) → ℝ := fun m => 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) * (1 + ‖freqPt D.L m‖) ^ (-Mx)
  have hq0 : ∀ m, 0 ≤ q m := fun m => by positivity
  obtain ⟨Z, hZ⟩ := lattice_bracket_sum_le (M := Mx) (by simp only [Mx]; linarith) ha
  have hqs : Summable q := by
    refine summable_of_sum_le hq0 (c := 2 * C ^ 2 * Z) fun S => ?_
    have : ∀ m ∈ S, q m ≤ 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) := fun m _ => by
      have h1 : (1 + ‖freqPt D.L m‖) ^ (-Mx) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (freqPt D.L m)]) (by linarith)
      have h3 : 0 ≤ 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) := by positivity
      exact mul_le_of_le_one_right h3 h1
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ S) (by positivity)
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  set E : ℕ → ℝ := fun N => 2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)
  have hE0 : ∀ N, 0 ≤ E N := fun N => by have := Real.rpow_nonneg (M.design.h_pos N).le Mx; positivity
  -- the bound on `|p_{kℓ}|²`
  have hpq : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∀ l ∈ D.K N, pSq (D.S f N) (D.w N) k l ≤ q (k + l) + E N := by
    intro N hN k hk l hl
    have r := sq_le_of_div_sqrt_le (M.positivity.var_pos N k hk) (M.positivity.var_pos N l hl)
      (norm_nonneg _) (H N hN k hk l hl).2
    rw [latticePt_add'] at r
    refine r.trans ?_
    simp only [q, E]
    nlinarith [sq_nonneg (C * (1 + ‖freqPt D.L (k + l)‖) ^ (-Mx) - C * D.h N ^ Mx)]
  have hinj : ∀ (k : Fin d → ℤ) (A : Finset (Fin d → ℤ)), Set.InjOn (fun l => k + l) A :=
    fun k A x _ y _ hxy => by simpa using hxy
  set X : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ l ∈ D.K N, (q (k + l) + E N)
  -- the error from `h^M`
  have hEt : Tendsto (fun N => 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hMx0).tendsto 0).comp M.design.h_tendsto
    rw [Real.zero_rpow (by simp only [Mx]; positivity)] at this
    simpa using this.const_mul (2 * C ^ 2 * (D.c * D.L + 1) ^ d)
  have hEle : ∀ N, D.h N ≤ 1 → (D.K N).card * E N ≤ 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx := by
    intro N hN1
    have := M.card_K_mul_le hN1
    have h1 : 0 ≤ D.h N ^ Mx := Real.rpow_nonneg (M.design.h_pos N).le _
    calc ((D.K N).card : ℝ) * E N
        = 2 * C ^ 2 * (((D.K N).card : ℝ) * D.h N ^ Mx) * D.h N ^ Mx := by simp only [E]; ring
      _ ≤ _ := by gcongr
  have hXsplit : ∀ N k, X N k = ∑ m ∈ (D.K N).image (fun l => k + l), q m + (D.K N).card * E N := by
    intro N k
    simp only [X]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_image (hinj k _)]
  have hqK : ∀ N k, ∑ m ∈ (D.K N).image (fun l => k + l), q m ≤ Q := fun N k =>
    sum_le_hasSum _ (fun m _ => hq0 m) hq
  -- the reduction to a weighted average

  have hlim : Tendsto (fun N => ∑ k ∈ D.K N, u N k ^ 2 * X N k) atTop (𝓝 0) := by
    refine wsum_tendsto_of_good D.K (fun r N k => ‖freqPt D.L k‖ < r ∨ k ∈ bdryLayer a (D.K N) r)
      (fun N k => u N k ^ 2) X (fun _ _ => sq_nonneg _)
      (W := W) (B := Q + 2 * C ^ 2 * (D.c * D.L + 1) ^ d)
      hW ?_ ?_ ?_
    · filter_upwards [M.h_eventually_le hh0] with N hN k hk
      have hN1 : D.h N ≤ 1 := hN.trans hh01
      refine ⟨Finset.sum_nonneg fun l _ => add_nonneg (hq0 _) (hE0 N), ?_⟩
      rw [hXsplit]
      have h1 : D.h N ^ Mx ≤ 1 := Real.rpow_le_one (M.design.h_pos N).le hN1 hMx0
      have h2 := hEle N hN1
      have h3 : 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx ≤ 2 * C ^ 2 * (D.c * D.L + 1) ^ d :=
        mul_le_of_le_one_right (by positivity) h1
      linarith [hqK N k]
    · intro ε hε
      obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q (by positivity : (0 : ℝ) < ε / 4)))
      set R1 := ∑ m ∈ s1, ‖freqPt D.L m‖
      have hR1 : ∀ m ∈ s1, ‖freqPt D.L m‖ ≤ R1 := fun m hm =>
        Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hm
      set q0 : ℕ := ⌈R1 / a⌉₊ + 1
      have hq0' : R1 < a * q0 := by
        have h1 : R1 / a ≤ ⌈R1 / a⌉₊ := Nat.le_ceil _
        have h2 : R1 ≤ a * ⌈R1 / a⌉₊ := by rwa [div_le_iff₀ ha, mul_comm] at h1
        simp only [q0]; push_cast; nlinarith
      refine ⟨a * q0, ?_⟩
      filter_upwards [M.h_eventually_le hh0, hEt.eventually (gt_mem_nhds (half_pos hε))] with N hN hEN k hk hgood
      have hN1 : D.h N ≤ 1 := hN.trans hh01
      push Not at hgood
      have hlex : ∀ m ∈ D.K N, lexPos m := fun m hm => by
        rw [M.K_eq, GaussianLean.mem_freqSet hL] at hm; exact hm.1
      have hk0 : ¬ (k ⟨0, hd⟩ < (q0 : ℤ)) := fun hlt => hgood.2 (mem_bdryLayer_of_coord ha hd hlex hk hlt)
      push Not at hk0
      have hk0' : (q0 : ℝ) ≤ (k ⟨0, hd⟩ : ℝ) := by exact_mod_cast hk0
      set T' := (D.K N).image (fun l => k + l)
      have hdisj : Disjoint s1 T' := by
        rw [Finset.disjoint_left]
        intro m hm hmT
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmT
        have h1 := coord_le_norm_add ha hd (hlex k hk) (hlex l hl)
        have h2 := hR1 _ hm
        have h3 : a * (q0 : ℝ) ≤ a * (k ⟨0, hd⟩ : ℝ) := mul_le_mul_of_nonneg_left hk0' ha.le
        linarith
      have e1 := hs1 (s1 ∪ T') Finset.subset_union_left
      have e2 := hs1 s1 le_rfl
      rw [Real.dist_eq, Finset.sum_union hdisj] at e1
      rw [Real.dist_eq] at e2
      have := abs_lt.1 e1
      have := abs_lt.1 e2
      rw [hXsplit]
      have := hEle N hN1
      linarith
    · intro r
      simpa only [Finset.sum_filter] using hbad r r
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (by positivity) (M.pSq_nonneg_J N k hk l hl)) ?_ hlim
  filter_upwards [M.h_eventually_le hh0] with N hN
  calc ∑ k ∈ D.K N, ∑ l ∈ D.K N, |u N k| * |u N l| *
        pSq (D.S f N) (D.w N) k l
      ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, (u N k ^ 2 * (q (k + l) + E N) +
          u N l ^ 2 * (q (l + k) + E N)) / 2 :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => by
          rw [add_comm l k]
          exact abs_mul_abs_mul_le (M.pSq_nonneg_J N k hk l hl) (hpq N hN k hk l hl)
    _ = ∑ k ∈ D.K N, u N k ^ 2 * X N k :=
        sum_sum_sym (D.K N) _ (fun k l => q (k + l) + E N) fun k l => by simp only [add_comm k l]


end Microergodic.GridModelPaper
