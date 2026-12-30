import MLEJets.GridTaper.CompanionConjJ0
import MLEJets.GridTaper.TaperTwoLoc
/-!
# Companion Theorem `thm:grid`(a), `J = 0`: completing the lattice (Step 2, item 3)
(companion paper: `proofs.tex`, proof of `thm:clt`, Step 2, item 3, Lemma `lem:locstat`; `appendix.tex`, Section
`app:grid`, "Uniform versions")

With `u_t(k) = t₀/√#𝒦_N` the Step-2 term is `t₀² #𝒦_N⁻¹ ∑_k |∑_{ℓ ∈ 𝒦_N} |r_{kℓ}|² - κ_χ|`. The proof splits
`𝒦_N` into

* good frequencies: `|k| ≥ ρ` and every `ℓ` with `|ℓ - k| ≤ r` lies in `𝒦_N`. There
  `∑_ℓ |r_{kℓ}|² = ∑_{|m| ≤ r} |r_{k,k+m}|² + (tail)`; the uniform local stationarity (`GridLocStat`) gives
  `|r_{k,k+m}|² ≈ ρ̃(m)`, the uniform `lem:loc` (`loc_bound`) makes the tail small, and `∑_{|m| ≤ r} ρ̃(m) ≈ κ_χ`;
* bad frequencies: a fixed finite set and the boundary layer of `𝒦_N` (`layer_ratio_tendsto` of the library,
  Lemma `lem:noconc`), a vanishing fraction of `𝒦_N` on which the row sums are bounded (`loc_bound`).

The uniform local stationarity on the grid and `∑_m ρ̃(m) = κ_χ` are the hypotheses of `step2_complete_J0_of`.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `#𝒦_N ≥ c₀ h_N^{-d}`, in the form `#𝒦_N⁻¹ ≤ h_N^d/c₀`. -/
lemma card_K_inv_le : ∃ c0 > 0, ∀ᶠ N in atTop, (0 : ℝ) < (D.K N).card ∧
    ((D.K N).card : ℝ)⁻¹ ≤ D.h N ^ d / c0 := by
  obtain ⟨c0, hc0, hev⟩ := M.diag_rate_zero
  have hd : (0 : ℝ) < (d : ℝ) / 2 := by have := M.d_pos; positivity
  simp only [M.gamma_zero, mul_zero, zero_sub, hd, ↓reduceIte] at hev
  refine ⟨c0, hc0, ?_⟩
  filter_upwards [hev] with N hN
  have hh := M.design.h_pos N
  rw [M.gramDiag_zero N, Real.rpow_neg hh.le, Real.rpow_natCast] at hN
  have hn : (0 : ℝ) < (D.K N).card := lt_of_lt_of_le (by positivity) hN
  refine ⟨hn, ?_⟩
  rw [inv_le_comm₀ hn (by positivity), inv_div]
  calc c0 / D.h N ^ d = c0 * (D.h N ^ d)⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := hN

/-- **The bad frequencies are a vanishing fraction of `𝒦_N`**: a fixed ball `|k| < ρ` and the boundary layer of
width `r` (Lemma `lem:noconc`). -/
theorem bad_ratio (ρ r : ℝ) : Tendsto (fun N => (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ ∨
    k ∈ bdryLayer (2 * π / D.L) (D.K N) r).card : ℝ) / (D.K N).card) atTop (𝓝 0) := by
  classical
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  have hd := M.d_pos
  obtain ⟨c0, hc0, hev⟩ := M.card_K_inv_le
  -- the boundary layer
  have hR : Tendsto (fun N => D.c * π / D.h N) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    simpa [div_eq_mul_inv] using this.const_mul_atTop (mul_pos hc Real.pi_pos)
  have hD : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d 0 (D.c * π / D.h N) ≤ ((D.K N).card : ℝ) := by
    refine ⟨c0 / (D.c * π) ^ d, by positivity, ?_⟩
    filter_upwards [hev] with N ⟨hn, hN⟩
    have hh := M.design.h_pos N
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [envRate, mul_zero, sub_zero, Real.rpow_natCast, hd', ↓reduceIte]
    have key : c0 / D.h N ^ d ≤ (D.K N).card := by
      have := (inv_le_comm₀ hn (by positivity)).1 hN
      rwa [inv_div] at this
    calc c0 / (D.c * π) ^ d * (D.c * π / D.h N) ^ d = c0 / D.h N ^ d := by
          rw [div_pow]; field_simp
      _ ≤ _ := key
  have hlay := layer_ratio_tendsto hd hL M.design.K0_pos le_rfl (by simp) hR hD r
  simp only [mul_zero, neg_zero, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hlay
  simp only [← M.K_eq] at hlay
  -- the fixed ball
  set ρ' := max ρ 0
  have hball : ∀ N, (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) ≤ (ρ' * D.L / π + 1) ^ d :=
    fun N => TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
      ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
  have hlim2 : Tendsto (fun N => (ρ' * D.L / π + 1) ^ d / c0 * D.h N ^ d) atTop (𝓝 0) := by
    simpa [zero_pow hd.ne'] using (M.design.h_tendsto.pow d).const_mul ((ρ' * D.L / π + 1) ^ d / c0)
  have hball' : Tendsto (fun N => (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) /
      (D.K N).card) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim2
    filter_upwards [hev] with N ⟨hn, hN⟩
    rw [div_eq_mul_inv]
    calc _ ≤ (ρ' * D.L / π + 1) ^ d * (D.h N ^ d / c0) :=
          mul_le_mul (hball N) hN (by positivity) (by positivity)
      _ = _ := by ring
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) (Eventually.of_forall fun N => ?_)
    (by simpa using hball'.add hlay)
  rw [← add_div]
  gcongr
  rw [Finset.filter_or]
  exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add le_rfl
    (Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2))

/-- The `lem:loc` bound on `|r_{kℓ}|²`: `|r_{kℓ}|² ≤ q(ℓ-k) + 2C²h^{2M}`, `q(m) = 2C²(1+|m|)^{-2M}`. -/
lemma rSq_le_q {C Mx h0 : ℝ} (H : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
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

/-- **The averaged completion error tends to 0**: `#𝒦_N⁻¹ ∑_k |∑_{ℓ ∈ 𝒦_N} |r_{kℓ}|² - κ| → 0`, given the
uniform local stationarity `|r_{kℓ}|² ≈ ρ̃(ℓ-k)` (for `|k| ≥ ρ`, `|ℓ-k| ≤ r`, `h` small) and `∑_m ρ̃(m) = κ`. -/
theorem avg_complete_tendsto {κ : ℝ} (ρt : (Fin d → ℤ) → ℝ) (hsum : HasSum ρt κ)
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r → |rSq (D.S f N) (D.w N) k l - ρt (l - k)| ≤ η) :
    Tendsto (fun N => ((D.K N).card : ℝ)⁻¹ *
      ∑ k ∈ D.K N, |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ|) atTop (𝓝 0) := by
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
    refine (Finset.sum_le_sum fun l hl => M.rSq_le_q H hN hk hl).trans ?_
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
  have hnn : ∀ N, 0 ≤ ((D.K N).card : ℝ)⁻¹ * ∑ k ∈ D.K N, |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| :=
    fun N => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε := b / 8 with hε_def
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
      refine (Finset.sum_le_sum fun l hl => M.rSq_le_q H hN0 hk (Finset.mem_filter.1 hl).1).trans ?_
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
  obtain ⟨c0, hc0, hevK⟩ := M.card_K_inv_le
  filter_upwards [(M.bad_ratio ρ r).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (B + 1))),
    hE.eventually (gt_mem_nhds hε), M.h_eventually_le hh0, M.h_eventually_le hh1, hevK] with N hbN hEN hN0 hN1 hKN
  have hn := hKN.1
  have hN01 : D.h N ≤ 1 := hN0.trans hh01
  set EN := ((D.K N).card : ℝ) * (2 * C ^ 2 * (D.h N ^ Mx * D.h N ^ Mx))
  set P : (Fin d → ℤ) → Prop := fun k => ‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer a (D.K N) r
  have hpt : ∀ k ∈ D.K N, |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤
      (4 * ε + EN) + (if P k then B else 0) := by
    intro k hk
    by_cases hP : P k
    · simp only [hP, ↓reduceIte]
      have h1 := hrow N hN0 k hk
      have h2 : 0 ≤ ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l := Finset.sum_nonneg fun l hl => hrS0 N k hk l hl
      have h3 : |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ| ≤ ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l + |κ| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h2]
      simp only [B]
      linarith
    · simp only [hP, ↓reduceIte]
      simpa using hgood N hN0 hN1 k hk hP
  have hsum' := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at hsum'
  have hEN : EN < ε := lt_of_le_of_lt (hEle N hN01) hEN
  have hbad : (((D.K N).filter P).card : ℝ) / (D.K N).card * B < ε := by
    have h0 : 0 ≤ (((D.K N).filter P).card : ℝ) / (D.K N).card := by positivity
    calc (((D.K N).filter P).card : ℝ) / (D.K N).card * B ≤
          (((D.K N).filter P).card : ℝ) / (D.K N).card * (B + 1) := by gcongr; linarith
      _ < ε / (B + 1) * (B + 1) := by gcongr
      _ = ε := by field_simp
  calc ((D.K N).card : ℝ)⁻¹ * ∑ k ∈ D.K N, |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - κ|
      ≤ ((D.K N).card : ℝ)⁻¹ * (((D.K N).card : ℝ) * (4 * ε + EN) + (((D.K N).filter P).card : ℝ) * B) := by
        gcongr
    _ = 4 * ε + EN + (((D.K N).filter P).card : ℝ) / (D.K N).card * B := by
        field_simp
    _ < 4 * ε + ε + ε := by linarith
    _ < b := by simp only [ε]; linarith

/-- **Step 2, completing the lattice, for `J = 0`**, from the uniform local stationarity on the grid and
`∑_m ρ̃(m) = κ_χ`. -/
theorem step2_complete_J0_of (ρt : (Fin d → ℤ) → ℝ) (hsum : HasSum ρt (kappaChi D.χ D.L))
    (Hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r → |rSq (D.S f N) (D.w N) k l - ρt (l - k)| ≤ η)
    (t : Fin 1 → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0) := by
  have h := (M.avg_complete_tendsto ρt hsum Hloc).const_mul (t 0 ^ 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  obtain ⟨c0, hc0, hev⟩ := M.card_K_inv_le
  filter_upwards [hev] with N ⟨hn, _⟩
  have hK : 0 < (D.K N).card := by exact_mod_cast hn
  simp only [M.uW_J0 N hK t, div_pow, Real.sq_sqrt hn.le, ← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- The limit weights `ρ̃(m) = |ĉ(-m)/ĉ(0)|²` (`= |ρ_χ(m)|²` for the paper's `ρ_χ`). -/
def rhoT (D : GridDesign d 0) (m : Fin d → ℤ) : ℝ :=
  ‖GaussianLean.Taper.chat D.χ (freqPt D.L (-m)) / GaussianLean.Taper.chat D.χ 0‖ ^ 2

omit M in
lemma abs_normSq_sub_le {x y : ℂ} {η : ℝ} (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ η) (hη1 : η ≤ 1) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 3 * η := by
  have h1 := norm_sub_norm_le x y
  have h2 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h2
  have hx : ‖x‖ ≤ 2 := by linarith
  have hab : |‖x‖ - ‖y‖| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
  rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  have := norm_nonneg x
  have := norm_nonneg y
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hab
  nlinarith

/-- **Uniform local stationarity on the grid** (Lemma `lem:locstat`, uniform version, in the `o(1)` form) from the
local slow variation of the folded density `f_h`: `|r_{kℓ}|² = ρ̃(ℓ-k) + o(1)` for `|ℓ - k| ≤ r`, `|k| ≥ ρ`. -/
theorem hloc_of_locSlow (hslow : TaperGrid.LocSlow (fun h => foldE h (CompanionLoc.gE f)) (1 - D.c)) :
    ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r →
        |rSq (D.S f N) (D.w N) k l - rhoT D (l - k)| ≤ η := by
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
  unfold rhoT
  calc _ ≤ 3 * η' := abs_normSq_sub_le hy Hk (min_le_left _ _)
    _ ≤ η := by have := min_le_right 1 (η / 3); linarith

end Microergodic.GridModelPaper

namespace Microergodic

/-- **`GridStep2J0` from two analytic inputs**: the local slow variation of the folded density and Parseval on the
torus, `∑_{m ∈ Λ} |ĉ(m)/ĉ(0)|² = κ_χ`. -/
theorem GridModelPaper.step2J0_of {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ}
    {e : Fin 1 → Freq d → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (hslow : GaussianLean.TaperGrid.LocSlow (fun h => foldE h (CompanionLoc.gE f)) (1 - D.c))
    (hpars : HasSum (GridModelPaper.rhoT D) (kappaChi D.χ D.L)) : GridStep2J0 D f where
  step2_complete := M.step2_complete_J0_of _ hpars (M.hloc_of_locSlow hslow)
  step2_conj := M.step2_conj_J0

/-- **Theorem `thm:grid`(a), `J = 0`**, from the model, the local slow variation of `f_h` and Parseval on the torus. -/
theorem thm_grid_a_J0_L (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR)
    (hslow : GaussianLean.TaperGrid.LocSlow (fun h => foldE h (CompanionLoc.gE f)) (1 - D.c))
    (hpars : HasSum (GridModelPaper.rhoT D) (kappaChi D.χ D.L))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, ProbabilityTheory.HasLaw (ξ N) (ProbabilityTheory.multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    MeasureTheory.TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_J0_F D f μ e β γ γR M (M.step2J0_of hslow hpars) ξ hξ hY

/-- **The pilot for `J = 0`**, from the model, the local slow variation of `f_h` and Parseval on the torus:
`h^{-d/2}(log μ̂^h_{N,0} - log μ_0) = O_P(1)`. -/
theorem grid_pilot_J0_L (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR)
    (hslow : GaussianLean.TaperGrid.LocSlow (fun h => foldE h (CompanionLoc.gE f)) (1 - D.c))
    (hpars : HasSum (GridModelPaper.rhoT D) (kappaChi D.χ D.L))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, ProbabilityTheory.HasLaw (ξ N) (ProbabilityTheory.multivariateGaussian 0 (D.S f N)) (P N)) :
    AsymptoticStats.IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  grid_pilot_J0_F D f μ e β γ γR M (M.step2J0_of hslow hpars) ξ hξ

end Microergodic
