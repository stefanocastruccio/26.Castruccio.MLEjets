import MLEJets.GridTaper.CompanionGeneralJ
import MLEJets.GridTaper.CompanionSlowJ0
/-!
# Companion `thm:grid`(a) for any `J`: the uniform local stationarity and the weighted completion
(companion paper: `proofs.tex`, proof of `thm:clt`, Step 2, item 3, Lemma `lem:locstat`; `appendix.tex`, Section
`app:grid`, "Uniform versions")

The `J = 0` machinery of `CompanionCompleteJ0`, `CompanionParsevalJ0`, `CompanionSlowJ0`, restated for a design
`GridDesign d J` with any number of basis functions (the proofs did not use `J = 0`, except `f_jet`):

* `rSq_le_q_J`, `rhoTJ`, **`hasSum_rhoTJ`** (Parseval on the torus), **`hloc_of_locSlow_J`**;
* `f_lower_J`, **`f_jet_J`** (`f = μ₀e₀(ω̂)|ω|^{-2β} + o(|ω|^{-2β})`: the jets `i ≥ 1` have `γ_i > 0`),
  `f_slow_J`, `gE_slow_J`, **`locSlow_gE_J`** (the local slow variation of the folded density);
* **`wavg_complete_tendsto`**: the completion error averaged with any weights `w_N(k) ≥ 0` of bounded total mass
  whose mass on the bad frequencies (a fixed ball and the boundary layer) vanishes. For `J = 0` the weights were
  `#𝒦_N⁻¹`; for general `J` they are `u_t(k)²`.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- The `lem:loc` bound on `|r_{kℓ}|²`: `|r_{kℓ}|² ≤ q(ℓ-k) + 2C²h^{2M}`, `q(m) = 2C²(1+|m|)^{-2M}`. -/
lemma rSq_le_q_J {C Mx h0 : ℝ} (H : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ /
        Real.sqrt (coefVar (D.S f N) (D.w N) k * coefVar (D.S f N) (D.w N) l) ≤
      C * (1 + ‖freqPt D.L k - freqPt D.L l‖) ^ (-Mx) + C * D.h N ^ Mx ∧
    ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ /
        Real.sqrt (coefVar (D.S f N) (D.w N) k * coefVar (D.S f N) (D.w N) l) ≤
      C * (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx) + C * D.h N ^ Mx)
    {N : ℕ} (hN : D.h N ≤ h0) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    rSq (D.S f N) (D.w N) k l ≤
      2 * C ^ 2 * (1 + ‖freqPt D.L (l - k)‖) ^ (-Mx) * (1 + ‖freqPt D.L (l - k)‖) ^ (-Mx) +
        2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx) := by
  have r := sq_le_of_div_sqrt_le (M.positivity.var_pos N k hk) (M.positivity.var_pos N l hl)
    (norm_nonneg _) (H N hN k hk l hl).1
  have e : ‖freqPt D.L k - freqPt D.L l‖ = ‖freqPt D.L (l - k)‖ := by
    rw [norm_sub_rev, latticePt_sub']
  rw [e] at r
  refine r.trans ?_
  nlinarith [sq_nonneg (C * (1 + ‖freqPt D.L (l - k)‖) ^ (-Mx) - C * D.h N ^ Mx)]

/-- **The weighted completion error tends to 0**: `∑_k w_N(k) |∑_{ℓ ∈ 𝒦_N} |r_{kℓ}|² - κ| → 0` for weights
`w_N ≥ 0` of bounded total mass whose mass on the bad frequencies (`|k| < ρ` or the boundary layer of width `r`)
tends to 0, given the uniform local stationarity `|r_{kℓ}|² ≈ ρ̃(ℓ-k)` and `∑_m ρ̃(m) = κ`. -/
theorem wavg_complete_tendsto {κ : ℝ} (ρt : (Fin d → ℤ) → ℝ) (hsum : HasSum ρt κ)
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r → |rSq (D.S f N) (D.w N) k l - ρt (l - k)| ≤ η)
    (w : ℕ → (Fin d → ℤ) → ℝ) (hw0 : ∀ N k, 0 ≤ w N k) {W : ℝ}
    (hW : ∀ᶠ N in atTop, ∑ k ∈ D.K N, w N k ≤ W)
    (hbad : ∀ ρ r : ℝ, Tendsto (fun N => ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r), w N k) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ D.K N, w N k * |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ|) atTop (𝓝 0) := by
  classical
  have hL := M.design.L_pos
  have hc := M.design.c_pos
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
      have h2 : 0 ≤ (1 + ‖freqPt D.L m‖) ^ (-Mx) := by positivity
      have h3 : 0 ≤ 2 * C ^ 2 * (1 + ‖freqPt D.L m‖) ^ (-Mx) := by positivity
      exact mul_le_of_le_one_right h3 h1
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ S) (by positivity)
  set Q := ∑' m, q m
  have hq := hqs.hasSum
  -- uniform row bound
  have hrow : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l ≤
      Q + (D.K N).card * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)) := by
    intro N hN k hk
    refine (Finset.sum_le_sum fun l hl => M.rSq_le_q_J H hN hk hl).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    gcongr
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (fun x _ y _ hxy => by simpa using hxy)]
    exact sum_le_hasSum _ (fun m _ => hq0 m) hq
  have hrS0 : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, 0 ≤ rSq (D.S f N) (D.w N) k l := by
    intro N k hk l hl
    unfold rSq
    have := M.positivity.var_pos N k hk
    have := M.positivity.var_pos N l hl
    positivity
  -- the error from `h^M`
  have hE : Tendsto (fun N => 2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hMx0).tendsto 0).comp M.design.h_tendsto
    rw [Real.zero_rpow (by simp only [Mx]; positivity)] at this
    simpa using this.const_mul (2 * C ^ 2 * (D.c * D.L + 1) ^ d)
  have hEle : ∀ N, D.h N ≤ 1 → (D.K N).card * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)) ≤
      2 * C ^ 2 * (D.c * D.L + 1) ^ d * D.h N ^ Mx := by
    intro N hN1
    have := M.card_K_mul_le hN1
    have h1 : 0 ≤ D.h N ^ Mx := Real.rpow_nonneg (M.design.h_pos N).le _
    calc ((D.K N).card : ℝ) * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx))
        = 2 * C ^ 2 * (((D.K N).card : ℝ) * D.h N ^ Mx) * D.h N ^ Mx := by ring
      _ ≤ _ := by gcongr
  -- the limit
  have hnn : ∀ N, 0 ≤ ∑ k ∈ D.K N, w N k * |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| :=
    fun N => Finset.sum_nonneg fun k _ => mul_nonneg (hw0 N k) (abs_nonneg _)
  set W' := max W 0
  have hW' : 0 ≤ W' := le_max_right _ _
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε := b / (8 * (W' + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (hsum.eventually (Metric.ball_mem_nhds κ hε))
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε))
  set r := ∑ m ∈ s0 ∪ s1, ‖freqPt D.L m‖
  have hr : ∀ m ∈ s0 ∪ s1, ‖freqPt D.L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hm
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Cr := (r * D.L / π + 1) ^ d
  have hCr : 0 ≤ Cr := by positivity
  set η := ε / (Cr + 1)
  have hη : 0 < η := by positivity
  have hCrη : Cr * η ≤ ε := by
    simp only [η]; rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨ρ, h1, hh1, Hl⟩ := Hloc η hη r
  -- the good frequencies
  have hgood : ∀ N, D.h N ≤ h0 → D.h N ≤ h1 → ∀ k ∈ D.K N,
      ¬ (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer a (D.K N) r) →
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤
        4 * ε + (D.K N).card * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)) := by
    intro N hN0 hN1 k hk hgk
    push Not at hgk
    obtain ⟨hkρ, hkb⟩ := hgk
    have hin : ∀ l, ‖freqPt D.L (l - k)‖ ≤ r → l ∈ D.K N := by
      intro l hl
      by_contra hlK
      exact hkb (mem_bdryLayer.2 ⟨hk, l, hlK, hl⟩)
    set G := (D.K N).filter fun l => ‖freqPt D.L (l - k)‖ ≤ r
    set T := (D.K N).filter fun l => ¬ ‖freqPt D.L (l - k)‖ ≤ r
    have hsplit := Finset.sum_filter_add_sum_filter_not (D.K N) (fun l => ‖freqPt D.L (l - k)‖ ≤ r)
      (fun l => rSq (D.S f N) (D.w N) k l)
    have hinjk : ∀ (A : Finset (Fin d → ℤ)), Set.InjOn (fun l => l - k) A :=
      fun A x _ y _ hxy => by simpa using hxy
    -- near part
    have hnear : |∑ l ∈ G, rSq (D.S f N) (D.w N) k l - ∑ m ∈ G.image (fun l => l - k), ρt m| ≤ ε := by
      rw [Finset.sum_image (hinjk G), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (G.card : ℝ) ≤ Cr := by
        have := TaperGrid.card_lat_le_of_norm_le hL hr0 (T := G.image fun l => l - k) fun m hm => by
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
          exact (Finset.mem_filter.1 hl).2
        rwa [Finset.card_image_of_injOn (hinjk G)] at this
      calc ∑ l ∈ G, |rSq (D.S f N) (D.w N) k l - ρt (l - k)| ≤ ∑ _l ∈ G, η :=
            Finset.sum_le_sum fun l hl => Hl N hN1 k hk l (Finset.mem_filter.1 hl).1 hkρ
              (Finset.mem_filter.1 hl).2
        _ = G.card * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Cr * η := by gcongr
        _ ≤ ε := hCrη
    have hs0G : s0 ⊆ G.image (fun l => l - k) := by
      intro m hm
      have hmr : ‖freqPt D.L m‖ ≤ r := hr m (Finset.mem_union_left _ hm)
      refine Finset.mem_image.2 ⟨m + k, Finset.mem_filter.2 ⟨hin _ (by simpa using hmr), by simpa using hmr⟩,
        by simp⟩
    have hκ : |∑ m ∈ G.image (fun l => l - k), ρt m - κ| < ε := by
      have := hs0 _ hs0G
      rwa [Real.dist_eq] at this
    -- far part
    have hfar : ∑ l ∈ T, rSq (D.S f N) (D.w N) k l ≤
        2 * ε + (D.K N).card * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx)) := by
      refine (Finset.sum_le_sum fun l hl => M.rSq_le_q_J H hN0 hk (Finset.mem_filter.1 hl).1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hTc : (T.card : ℝ) ≤ (D.K N).card := by exact_mod_cast Finset.card_filter_le _ _
      have hpos : 0 ≤ 2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx) := by
        have := Real.rpow_nonneg (M.design.h_pos N).le Mx; positivity
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hTc hpos)
      rw [← Finset.sum_image (f := q) (g := fun l => l - k) (hinjk T)]
      set T' := T.image fun l => l - k
      have hdisj : Disjoint s1 T' := by
        rw [Finset.disjoint_left]
        intro m hm hmT
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmT
        exact (Finset.mem_filter.1 hl).2 (hr _ (Finset.mem_union_right _ hm))
      have e1 := hs1 (s1 ∪ T') Finset.subset_union_left
      have e2 := hs1 s1 le_rfl
      rw [Real.dist_eq, Finset.sum_union hdisj] at e1
      rw [Real.dist_eq] at e2
      have := abs_lt.1 e1
      have := abs_lt.1 e2
      linarith
    rw [← hsplit]
    have hfar0 : 0 ≤ ∑ l ∈ T, rSq (D.S f N) (D.w N) k l :=
      Finset.sum_nonneg fun l hl => hrS0 N k hk l (Finset.mem_filter.1 hl).1
    calc |∑ l ∈ G, rSq (D.S f N) (D.w N) k l + ∑ l ∈ T, rSq (D.S f N) (D.w N) k l - κ|
        ≤ |∑ l ∈ G, rSq (D.S f N) (D.w N) k l - ∑ m ∈ G.image (fun l => l - k), ρt m| +
          |∑ m ∈ G.image (fun l => l - k), ρt m - κ| + ∑ l ∈ T, rSq (D.S f N) (D.w N) k l := by
          have e : ∑ l ∈ G, rSq (D.S f N) (D.w N) k l + ∑ l ∈ T, rSq (D.S f N) (D.w N) k l - κ =
            (∑ l ∈ G, rSq (D.S f N) (D.w N) k l - ∑ m ∈ G.image (fun l => l - k), ρt m) +
            (∑ m ∈ G.image (fun l => l - k), ρt m - κ) + ∑ l ∈ T, rSq (D.S f N) (D.w N) k l := by ring
          rw [e]
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_of_nonneg hfar0]
      _ ≤ ε + ε + (2 * ε + (D.K N).card * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx))) := by
          gcongr
      _ = _ := by ring
  -- all frequencies
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  set B := Q + |κ|
  have hB : 0 ≤ B := by positivity
  filter_upwards [(hbad ρ r).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (B + 1))),
    hE.eventually (gt_mem_nhds hε), M.h_eventually_le hh0, M.h_eventually_le hh1, hW] with N hbN hEN hN0 hN1 hWN
  have hN01 : D.h N ≤ 1 := hN0.trans hh01
  set EN := ((D.K N).card : ℝ) * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx))
  have hEN0 : 0 ≤ EN := by
    have := Real.rpow_nonneg (M.design.h_pos N).le Mx; positivity
  set P : (Fin d → ℤ) → Prop := fun k => ‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer a (D.K N) r
  have hpt : ∀ k ∈ D.K N, w N k * |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤
      w N k * (4 * ε + EN) + (if P k then w N k * B else 0) := by
    intro k hk
    have hw := hw0 N k
    by_cases hP : P k
    · simp only [hP, ↓reduceIte]
      have h1 := hrow N hN0 k hk
      have h2 : 0 ≤ ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l := Finset.sum_nonneg fun l hl => hrS0 N k hk l hl
      have h3 : |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤ ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l + |κ| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h2]
      have h4 : |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤ (4 * ε + EN) + B := by
        simp only [B]; linarith
      nlinarith
    · simp only [hP, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (by simpa using hgood N hN0 hN1 k hk hP) hw
  have hsum' := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul] at hsum'
  have hEN : EN < ε := lt_of_le_of_lt (hEle N hN01) hEN
  have hbad' : (∑ k ∈ (D.K N).filter P, w N k) * B < ε := by
    have h0 : 0 ≤ ∑ k ∈ (D.K N).filter P, w N k := Finset.sum_nonneg fun k _ => hw0 N k
    calc (∑ k ∈ (D.K N).filter P, w N k) * B ≤ (∑ k ∈ (D.K N).filter P, w N k) * (B + 1) := by
          gcongr; linarith
      _ < ε / (B + 1) * (B + 1) := by gcongr
      _ = ε := by field_simp
  have hWN' : ∑ k ∈ D.K N, w N k ≤ W' := hWN.trans (le_max_left _ _)
  have hεW : (4 * ε + EN) * W' ≤ 5 * ε * W' := by gcongr; linarith
  have h5 : 5 * ε * W' + ε < b := by
    have e : 5 * ε * W' + ε = b * (5 * W' + 1) / (8 * (W' + 1)) := by simp only [ε]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith
  calc ∑ k ∈ D.K N, w N k * |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ|
      ≤ (∑ k ∈ D.K N, w N k) * (4 * ε + EN) + (∑ k ∈ (D.K N).filter P, w N k) * B := hsum'
    _ ≤ W' * (4 * ε + EN) + (∑ k ∈ (D.K N).filter P, w N k) * B := by
        gcongr
    _ < 5 * ε * W' + ε := by nlinarith
    _ < b := h5

/-- The limit weights `ρ̃(m) = |ĉ(-m)/ĉ(0)|²` (any `J`). -/
def rhoTJ (D : GridDesign d J) (m : Fin d → ℤ) : ℝ :=
  ‖GaussianLean.Taper.chat D.χ (freqPt D.L (-m)) / GaussianLean.Taper.chat D.χ 0‖ ^ 2

theorem hasSum_rhoTJ : HasSum (rhoTJ D) (kappaChi D.χ D.L) := by
  obtain ⟨a, ha⟩ := M.design.chi_cube
  have h := hasSum_norm_chat_sq M.isTaper M.design.L_pos (a := fun i => a i) ha
  have h2 := ((Equiv.neg (Fin d → ℤ)).hasSum_iff.2 h).div_const ((∫ x, D.χ x ^ 2) ^ 2)
  unfold kappaChi
  convert h2 using 1
  funext m
  simp only [rhoTJ, Function.comp_apply, Equiv.neg_apply, chat_zero, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rfl


/-- **Uniform local stationarity on the grid** (Lemma `lem:locstat`, uniform version, in the `o(1)` form) from the
local slow variation of the folded density `f_h`: `|r_{kℓ}|² = ρ̃(ℓ-k) + o(1)` for `|ℓ - k| ≤ r`, `|k| ≥ ρ`. -/
theorem hloc_of_locSlow_J (hslow : TaperGrid.LocSlow (fun h => foldE h (CompanionLoc.gE f)) (1 - D.c)) :
    ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r →
        |rSq (D.S f N) (D.w N) k l - rhoTJ D (l - k)| ≤ η := by
  intro η hη r
  obtain ⟨Cf, c0, CI, hF⟩ := M.gridHyp_gE
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set η' := min 1 (η / 3)
  have hη' : 0 < η' := lt_min one_pos (by positivity)
  obtain ⟨ρ, h0, hh0, H⟩ := TaperGrid.taper_two_second_loc hF hslow M.isTaper (GridModelPaper.chi_ne M)
    (by linarith : 0 < 1 - D.c) (by linarith) (max r 0) (le_max_right _ _) η' hη'
  refine ⟨ρ, min h0 1, by positivity, fun N hN k hk l hl hkρ hlk => ?_⟩
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_right _ _)
  have hhh0 : D.h N ≤ h0 := hN.trans (min_le_left _ _)
  have hg := M.foldDens_gE hh hh1
  have hf : Integrable f := M.positivity.f_int
  have hm := M.design.pts_inj N
  have hχ := M.chi_off N
  have eC := coefCov_eq_Pkl (χ := D.χ) hf hh hm hχ hg (freqPt D.L k) (freqPt D.L l)
  have eV : ∀ q : Fin d → ℤ, coefVar (D.S f N) (D.w N) q =
      Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L q) :=
    fun q => coefVar_eq_Nk (χ := D.χ) hf hh hm hχ hg (freqPt D.L q)
  have hvk := M.positivity.var_pos N k hk
  have hvl := M.positivity.var_pos N l hl
  have hdist : ‖freqPt D.L k - freqPt D.L l‖ ≤ max r 0 := by
    rw [norm_sub_rev, latticePt_sub']; exact hlk.trans (le_max_left _ _)
  have Hk := H (D.h N) hh hhh0 _ (M.mem_Chd hk) _ (M.mem_Chd hl) hkρ hdist
  have e1 : rSq (D.S f N) (D.w N) k l = ‖Pkl (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L k) (freqPt D.L l) /
      ((Real.sqrt (Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L k) *
        Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L l)) : ℝ) : ℂ)‖ ^ 2 := by
    unfold rSq
    rw [show coefCov (D.S f N) (D.w N k) (D.w N l) = _ from eC, eV k, eV l]
    rw [eV k] at hvk; rw [eV l] at hvl
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (mul_pos hvk hvl).le]
  have e2 : freqPt D.L k - freqPt D.L l = freqPt D.L (-(l - k)) := by
    rw [neg_sub, latticePt_sub']
  rw [e2] at Hk
  have hy : ‖GaussianLean.Taper.chat D.χ (freqPt D.L (-(l - k))) / GaussianLean.Taper.chat D.χ 0‖ ≤ 1 := by
    have hI2 : 0 < ∫ x, D.χ x ^ 2 := by
      have hN0 := integral_norm_sq_chiHat_pos M.isTaper (GridModelPaper.chi_ne M)
      rw [integral_norm_sq_chiHat M.isTaper] at hN0
      exact pos_of_mul_pos_right hN0 (by positivity)
    rw [norm_div, chat_zero, Complex.norm_real, Real.norm_of_nonneg hI2.le, div_le_one hI2]
    exact norm_chat_le _ _
  rw [e1]
  unfold rhoTJ
  calc _ ≤ 3 * η' := abs_normSq_sub_le hy Hk (min_le_left _ _)
    _ ≤ η := by have := min_le_right 1 (η / 3); linarith


/-- `f ≥ c|ω|^{-2β}` for `|ω| ≥ 1`. -/
lemma f_lower_J : ∃ c > 0, ∀ ω : Freq d, 1 ≤ ‖ω‖ → c * ‖ω‖ ^ (-(2 * β)) ≤ f ω := by
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.density.asymp
  have hβ := M.beta_nonneg
  refine ⟨c₁ / 2 ^ (2 * β), by positivity, fun ω hω => ?_⟩
  have h1 := rpow_norm_le_bracket hβ hω
  have h2 : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  calc c₁ / 2 ^ (2 * β) * ‖ω‖ ^ (-(2 * β)) ≤ c₁ / 2 ^ (2 * β) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c₁ * (1 + ‖ω‖) ^ (-(2 * β)) := by field_simp
    _ ≤ f ω := (hb ω).1


/-- **The leading jet of `f`** (any `J`): `|f(ω) - μ₀e₀(ω̂)|ω|^{-2β}| ≤ φ(|ω|)|ω|^{-2β}` for `|ω| ≥ 1`, with
`φ → 0`. The basis is upper triangular in the jets (`T_{j0} = 0` for `j ≥ 1`), the jets `i ≥ 1` have `γ_i > 0` and
the remainders have order `γR > 0`. -/
lemma f_jet_J : ∃ φ : ℝ → ℝ, Tendsto φ atTop (𝓝 0) ∧ ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| ≤ φ ‖ω‖ * ‖ω‖ ^ (-(2 * β)) := by
  obtain ⟨K1, hK1⟩ := M.abs_rem_le
  obtain ⟨T, C, hT1, hTlow, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE⟩ := M.e_bdd
  have hγR : 0 < γR := by
    have := M.gammaR; have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
    linarith
  have hγs : ∀ i : Fin J, 0 < γ i.succ := fun i => by
    have := M.gamma_mono (Fin.succ_pos i); rwa [M.gamma_zero] at this
  set A := |K1| + ∑ j, |μ j| * |C|
  refine ⟨fun x => A * x ^ (-γR) + ∑ j, ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * x ^ (-γ i.succ), ?_, ?_⟩
  · have h1 := (tendsto_rpow_neg_atTop hγR).const_mul A
    have h2 : Tendsto (fun x : ℝ => ∑ j, ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * x ^ (-γ i.succ)) atTop
        (𝓝 (∑ j : Fin (J + 1), ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * 0)) :=
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
        (tendsto_rpow_neg_atTop (hγs i)).const_mul _
    simpa using h1.add h2
  intro ω hω
  set n := ‖ω‖
  have hn : 0 < n := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hn)
  have hP : 0 ≤ n ^ (-(2 * β)) := Real.rpow_nonneg hn.le _
  have hsplit : ∀ s : ℝ, n ^ (-(2 * β + s)) = n ^ (-s) * n ^ (-(2 * β)) := fun s => by
    rw [← Real.rpow_add hn]; congr 1; ring
  -- the three parts
  have hr : |f ω - ∑ j, μ j * D.b j ω| ≤ |K1| * n ^ (-γR) * n ^ (-(2 * β)) := by
    have := hK1 ω
    have heq : (f - ∑ j, μ j • D.b j) ω = f ω - ∑ j, μ j * D.b j ω := by simp [Finset.sum_apply]
    rw [heq] at this
    refine this.trans ?_
    have hb := bracket_le_norm_rpow hn (by linarith [M.beta_nonneg] : 0 ≤ 2 * β + γR)
    rw [mul_assoc, ← hsplit]
    calc K1 * (1 + n) ^ (-(2 * β + γR)) ≤ |K1| * (1 + n) ^ (-(2 * β + γR)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ |K1| * n ^ (-(2 * β + γR)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hb : ∀ j, |D.b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω| ≤ |C| * n ^ (-γR) * n ^ (-(2 * β)) := by
    intro j
    have := hexp j 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [mul_assoc, ← hsplit]
    simpa using this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hn.le _))
  have hjet : ∀ i : Fin J, |jetTerm (e i.succ) (2 * β + γ i.succ) ω| ≤ |E| * n ^ (-γ i.succ) * n ^ (-(2 * β)) := by
    intro i
    rw [mul_assoc, ← hsplit, jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
    exact mul_le_mul_of_nonneg_right ((hE _ _ hsph).trans (le_abs_self _)) (Real.rpow_nonneg hn.le _)
  -- the algebra: `∑_j μ_j ∑_i T_{ji} p_i = μ₀ p₀ + ∑_j μ_j ∑_{i ≥ 1} T_{ji} p_i`
  have hT0 : ∑ j, μ j * T j 0 = μ 0 := by
    rw [Fin.sum_univ_succ, hT1 0, mul_one]
    simp [hTlow 0 _ (Fin.succ_pos _)]
  have halg : ∑ j, μ j * ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω =
      μ 0 * jetTerm (e 0) (2 * β) ω +
        ∑ j, μ j * ∑ i : Fin J, T j i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) ω := by
    simp_rw [Fin.sum_univ_succ (f := fun i => T _ i * jetTerm (e i) (2 * β + γ i) ω), mul_add,
      Finset.sum_add_distrib, M.gamma_zero, add_zero]
    congr 1
    rw [← hT0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have heq : f ω - μ 0 * jetTerm (e 0) (2 * β) ω = (f ω - ∑ j, μ j * D.b j ω) +
      ∑ j, μ j * (D.b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω) +
      ∑ j, μ j * ∑ i : Fin J, T j i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) ω := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [halg]; ring
  rw [heq]
  have hB : |∑ j, μ j * (D.b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω)| ≤
      ∑ j, |μ j| * |C| * n ^ (-γR) * n ^ (-(2 * β)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, show |μ j| * |C| * n ^ (-γR) * n ^ (-(2 * β)) =
      |μ j| * (|C| * n ^ (-γR) * n ^ (-(2 * β))) by ring]
    exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  have hJ : |∑ j, μ j * ∑ i : Fin J, T j i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) ω| ≤
      ∑ j, ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * n ^ (-γ i.succ) * n ^ (-(2 * β)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hjet i) (mul_nonneg (abs_nonneg (μ j)) (abs_nonneg (T j i.succ)))
    calc |μ j| * (|T j i.succ| * |jetTerm (e i.succ) (2 * β + γ i.succ) ω|)
        = |μ j| * |T j i.succ| * |jetTerm (e i.succ) (2 * β + γ i.succ) ω| := by ring
      _ ≤ |μ j| * |T j i.succ| * (|E| * n ^ (-γ i.succ) * n ^ (-(2 * β))) := this
      _ = _ := by ring
  refine (abs_add_three _ _ _).trans ?_
  have e2 : (A * n ^ (-γR) + ∑ j, ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * n ^ (-γ i.succ)) * n ^ (-(2 * β)) =
      |K1| * n ^ (-γR) * n ^ (-(2 * β)) + ∑ j, |μ j| * |C| * n ^ (-γR) * n ^ (-(2 * β)) +
      ∑ j, ∑ i : Fin J, |μ j| * |T j i.succ| * |E| * n ^ (-γ i.succ) * n ^ (-(2 * β)) := by
    simp only [A, add_mul, Finset.sum_mul]
  rw [e2]
  linarith

/-- **Slow variation of `f` at infinity** (any `J`): `|f(ω+ζ) - f(ω)| ≤ εf(ω)` for `|ζ| ≤ R`, `|ω| ≥ ρ`. -/
theorem f_slow_J : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    |f (ω + ζ) - f ω| ≤ ε * f ω := by
  intro R hR ε hε
  obtain ⟨c, hc, hlow⟩ := M.f_lower_J
  obtain ⟨φ, hφ, hjet⟩ := M.f_jet_J
  have hμ := M.density.mu0_pos
  have hβ := M.beta_nonneg
  obtain ⟨ρ1, hρ1, hJ⟩ := jet_slow (M.basis.e_cont 0) (2 * β) hR (ε := ε * c / (3 * μ 0)) (by positivity)
  set η := ε * c / (3 * (2 ^ (2 * β) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨ρ0, hρ0⟩ := eventually_atTop.1 (hφ.eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨max (max (2 * ρ0) ρ1) (2 * R + 2), fun ω ζ hω hζ => ?_⟩
  have hω0 : 2 * ρ0 ≤ ‖ω‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω
  have hω1 : ρ1 ≤ ‖ω‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω
  have hω2 : 2 * R + 2 ≤ ‖ω‖ := le_trans (le_max_right _ _) hω
  set n := ‖ω‖ with hn_def
  have hn : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hnn : |‖ω + ζ‖ - n| ≤ ‖ζ‖ := by
    have := abs_norm_sub_norm_le (ω + ζ) ω
    rwa [add_sub_cancel_left] at this
  have hn' : n / 2 ≤ ‖ω + ζ‖ := by have := (abs_le.1 hnn).1; linarith
  have hn'1 : 1 ≤ ‖ω + ζ‖ := by linarith
  have hpow' : ‖ω + ζ‖ ^ (-(2 * β)) ≤ 2 ^ (2 * β) * n ^ (-(2 * β)) := by
    calc ‖ω + ζ‖ ^ (-(2 * β)) ≤ (n / 2) ^ (-(2 * β)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn' (by linarith)
      _ = 2 ^ (2 * β) * n ^ (-(2 * β)) := by
        rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv, mul_comm]
  have hφ1 : |φ ‖ω + ζ‖| < η := by
    have := hρ0 ‖ω + ζ‖ (by linarith); rwa [Real.dist_eq, sub_zero] at this
  have hφ2 : |φ n| < η := by
    have := hρ0 n (by linarith); rwa [Real.dist_eq, sub_zero] at this
  have hP : 0 ≤ n ^ (-(2 * β)) := Real.rpow_nonneg hn.le _
  have hP' : 0 ≤ ‖ω + ζ‖ ^ (-(2 * β)) := Real.rpow_nonneg (norm_nonneg _) _
  have hq := hJ ω ζ hω1 hζ
  have h1 : |f (ω + ζ) - μ 0 * jetTerm (e 0) (2 * β) (ω + ζ)| ≤ ε * c / 3 * n ^ (-(2 * β)) := by
    refine (hjet (ω + ζ) hn'1).trans ?_
    calc φ ‖ω + ζ‖ * ‖ω + ζ‖ ^ (-(2 * β)) ≤ η * (2 ^ (2 * β) * n ^ (-(2 * β))) :=
          mul_le_mul ((le_abs_self _).trans hφ1.le) hpow' hP' hη.le
      _ ≤ ε * c / 3 * n ^ (-(2 * β)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hP
          simp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : 0 ≤ ε * c := by positivity
          nlinarith
  have h2 : |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| ≤ ε * c / 3 * n ^ (-(2 * β)) := by
    refine (hjet ω hn1).trans ?_
    refine mul_le_mul_of_nonneg_right (((le_abs_self _).trans hφ2.le).trans ?_) hP
    simp only [η]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ε * c := by positivity
    have : (0 : ℝ) < 2 ^ (2 * β) := by positivity
    nlinarith
  have hfl := hlow ω hn1
  have heq : f (ω + ζ) - f ω = (f (ω + ζ) - μ 0 * jetTerm (e 0) (2 * β) (ω + ζ)) +
      μ 0 * (jetTerm (e 0) (2 * β) (ω + ζ) - jetTerm (e 0) (2 * β) ω) -
      (f ω - μ 0 * jetTerm (e 0) (2 * β) ω) := by ring
  have hmid : |μ 0 * (jetTerm (e 0) (2 * β) (ω + ζ) - jetTerm (e 0) (2 * β) ω)| ≤ ε * c / 3 * n ^ (-(2 * β)) := by
    rw [abs_mul, abs_of_pos hμ]
    calc μ 0 * |jetTerm (e 0) (2 * β) (ω + ζ) - jetTerm (e 0) (2 * β) ω|
        ≤ μ 0 * (ε * c / (3 * μ 0) * n ^ (-(2 * β))) := mul_le_mul_of_nonneg_left hq hμ.le
      _ = ε * c / 3 * n ^ (-(2 * β)) := by field_simp
  rw [heq]
  calc |_ + _ - _| ≤ |f (ω + ζ) - μ 0 * jetTerm (e 0) (2 * β) (ω + ζ)| +
        |μ 0 * (jetTerm (e 0) (2 * β) (ω + ζ) - jetTerm (e 0) (2 * β) ω)| +
        |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| := by
        refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ ε * (c * n ^ (-(2 * β))) := by linarith
    _ ≤ ε * f ω := mul_le_mul_of_nonneg_left hfl hε.le


/-- Slow variation of the even part `gE f`, in the coordinates of the folding. -/
theorem gE_slow_J : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ y : Fin d → ℝ,
    ρ ≤ ‖(WithLp.toLp 2 y : Freq d)‖ → ∀ ζ : Freq d, ‖ζ‖ ≤ R →
      |gE f (y + WithLp.ofLp ζ) - gE f y| ≤ ε * gE f y := by
  intro R hR ε hε
  obtain ⟨ρ, hρ⟩ := M.f_slow_J R hR ε hε
  refine ⟨ρ, fun y hy ζ hζ => ?_⟩
  set ω : Freq d := WithLp.toLp 2 y
  have e1 : (WithLp.toLp 2 (y + WithLp.ofLp ζ) : Freq d) = ω + ζ := by
    rw [WithLp.toLp_add, WithLp.toLp_ofLp]
  have a1 := hρ ω ζ hy hζ
  have a2 := hρ (-ω) (-ζ) (by rwa [norm_neg]) (by rwa [norm_neg])
  simp only [gE, fsym, e1]
  rw [neg_add]
  have : (f (ω + ζ) + f (-ω + -ζ)) / 2 - (f ω + f (-ω)) / 2 =
      ((f (ω + ζ) - f ω) + (f (-ω + -ζ) - f (-ω))) / 2 := by ring
  rw [this, abs_div, abs_two]
  have := abs_add_le (f (ω + ζ) - f ω) (f (-ω + -ζ) - f (-ω))
  linarith

/-- **(H1)**: the local slow variation of the folded companion density on `C_h^{1-c}`. -/
theorem locSlow_gE_J : LocSlow (fun h => foldE h (gE f)) (1 - D.c) :=
  locSlow_foldE_of_slow (fun h hh hh1 y => (M.foldDens_gE hh hh1).summable y) M.gE_slow_J
    (by linarith [M.design.c_lt_one])

end Microergodic.GridModelPaper
