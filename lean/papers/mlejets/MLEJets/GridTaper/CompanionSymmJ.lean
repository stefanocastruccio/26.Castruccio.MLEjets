import MLEJets.GridTaper.CompanionRestJ2

/-!
# Companion `thm:grid`(a) for any `J`: `step2_symm` from the regularity of the regressors
(companion paper: `proofs.tex`, proof of `thm:clt`, Step 2, item 2; `appendix.tex`, Section `app:grid`, smoothing
lemma `a^h_j(k) = |k|^{-γ_j} g_j(hk) + o(|k|^{-γ_j})`)

`RegSlow`: the regressors vary slowly on the lattice, `|a^h_j(k) - a^h_j(ℓ)| ≤ ε|k|^{-γ_j}` for `|ℓ - k| ≤ r`,
`|k| ≥ ρ(ε, r)`, uniformly in `h`. It is a consequence of the paper's smoothing lemma (`g_j` uniformly continuous on
`C_c`, `|ℓ|/|k| → 1`). From it, the lower rates and `H̃_N → G_c`:

* `uW_sub_sq_le_sum` (general): `(u_t(k) - u_t(ℓ))² ≤ C ∑_j (a_j(k) - a_j(ℓ))²/D_{N,jj}`;
* `symm_a_tendsto`: `∑_{k,ℓ} |r_{kℓ}|² (a_j(k) - a_j(ℓ))²/D_{N,jj} → 0` (near pairs: `RegSlow` and the mass bound
  `∑_k |k|^{-2γ_j} = O(D_{N,jj})`; far pairs: the `lem:loc` tail and `∑_k a_j(k)² = D_{N,jj}`; a fixed ball: `D → ∞`);
* **`step2_symm_J`**; **`GridRegJ`** (lower rates, `normGram_tendsto`, `RegSlow`) gives `GridRestJ2`;
  **`thm_grid_a_J_reg`**.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson
open AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.CompanionLoc

variable {ι : Type*} {p : ℕ}

/-- **`(u_t(k) - u_t(ℓ))² ≤ C ∑_j (a_j(k) - a_j(ℓ))²/D_{jj}`** eventually. -/
theorem uW_sub_sq_le_sum {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)) (t : Fin p → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ k l, (uW (K N) (a N) t k - uW (K N) (a N) t l) ^ 2 ≤
      C * ∑ j, (a N k j - a N l j) ^ 2 / gramDiag (K N) (a N) j := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpd.det_pos.ne'
  have hinv := tendsto_matrix_inv hG hGu
  set y : ℕ → Fin p → ℝ := fun N => (normGram (K N) (a N))⁻¹ *ᵥ t
  have hy : Tendsto y atTop (𝓝 (G⁻¹ *ᵥ t)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hinv
  set Y := ‖G⁻¹ *ᵥ t‖ + 1
  have hY : 0 ≤ Y := by positivity
  refine ⟨Y ^ 2 * p, by positivity, ?_⟩
  have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp hG
  filter_upwards [eventually_all.mpr fun j => (hD j).eventually_gt_atTop 0,
    hdet.eventually_ne hGu.ne_zero, hy.eventually (Metric.ball_mem_nhds _ one_pos)] with N hDN hN hyN k l
  have hyb : ∀ j, |y N j| ≤ Y := fun j => by
    have h1 : ‖y N - G⁻¹ *ᵥ t‖ < 1 := by rwa [dist_eq_norm] at hyN
    have h3 : ‖y N j‖ ≤ ‖y N‖ := norm_le_pi_norm (y N) j
    have h4 := norm_sub_norm_le (y N) (G⁻¹ *ᵥ t)
    rw [← Real.norm_eq_abs]; simp only [Y]; linarith
  have hHN := isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)
  have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
    rw [transpose_nonsing_inv, normGram_transpose]
  set v : Fin p → ℝ := a N k - a N l
  set x : Fin p → ℝ := fun j => (Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * |v j|
  have hx0 : ∀ j, 0 ≤ x j := fun j => by positivity
  have hdiff : uW (K N) (a N) t k - uW (K N) (a N) t l =
      t ⬝ᵥ ((normGram (K N) (a N))⁻¹ *ᵥ (invSqrtD (K N) (a N) *ᵥ v)) := by
    rw [uW_eq_normGram _ _ hDN hHN, uW_eq_normGram _ _ hDN hHN, ← dotProduct_sub, ← mulVec_sub,
      ← mulVec_sub]
  have hU : |uW (K N) (a N) t k - uW (K N) (a N) t l| ≤ ∑ j, Y * x j := by
    rw [hdiff, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hyb j) (hx0 j)
  have hxsq : ∀ j, x j ^ 2 = (a N k j - a N l j) ^ 2 / gramDiag (K N) (a N) j := fun j => by
    simp only [x, v, Pi.sub_apply]
    rw [mul_pow, inv_pow, Real.sq_sqrt (hDN j).le, sq_abs, div_eq_inv_mul]
  calc (uW (K N) (a N) t k - uW (K N) (a N) t l) ^ 2 = |uW (K N) (a N) t k - uW (K N) (a N) t l| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∑ j, Y * x j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
    _ = Y ^ 2 * (∑ j, x j) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ Y ^ 2 * (p * ∑ j, x j ^ 2) := by
        gcongr
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    _ = Y ^ 2 * p * ∑ j, (a N k j - a N l j) ^ 2 / gramDiag (K N) (a N) j := by simp only [hxsq]; ring

end Microergodic.CompanionLoc

namespace Microergodic

/-- **Slow variation of the regressors on the lattice**, uniformly in `h` (consequence of the smoothing lemma). -/
def RegSlow {d J : ℕ} (D : GridDesign d J) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∀ j, ∀ ε > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r → |D.a N k j - D.a N l j| ≤ ε * ‖freqPt D.L k‖ ^ (-γ j)

end Microergodic

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

set_option maxHeartbeats 1000000 in
/-- **The symmetric Step-2 term per regressor**: `∑_{k,ℓ} |r_{kℓ}|² (a_j(k) - a_j(ℓ))²/D_{N,jj} → 0`. -/
theorem symm_a_tendsto (hr : DiagRate D γ) (hreg : RegSlow D γ) (j : Fin (J + 1)) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j)) atTop (𝓝 0) := by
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
  have hrq : ∀ N, D.h N ≤ h0 → ∀ k ∈ D.K N, ∀ l ∈ D.K N, rSq (D.S f N) (D.w N) k l ≤ q (l - k) + E N :=
    fun N hN k hk l hl => M.rSq_le_q_J H hN hk hl
  have hrS0 : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, 0 ≤ rSq (D.S f N) (D.w N) k l := by
    intro N k hk l hl
    unfold rSq
    have := M.positivity.var_pos N k hk
    have := M.positivity.var_pos N l hl
    positivity
  -- row and column sums
  have hrow : ∀ N k, ∑ l ∈ D.K N, (q (l - k) + E N) ≤ Q + (D.K N).card * E N := by
    intro N k
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    gcongr
    rw [← Finset.sum_image (f := q) (g := fun l => l - k) (fun x _ y _ hxy => by simpa using hxy)]
    exact sum_le_hasSum _ (fun m _ => hq0 m) hq
  -- the mass bound and the regressor bound
  have hDt := M.diag_tendsto_of_rate hr j
  have hR : Tendsto (fun N => D.c * π / D.h N) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    simpa [div_eq_mul_inv] using this.const_mul_atTop (mul_pos hc Real.pi_pos)
  obtain ⟨Bm, hBm⟩ := env_mass_freqSet M.d_pos hL M.design.K0_pos (M.gamma_nonneg j)
    (by have := M.gamma_le j; linarith) hR (M.envRate_le hr j)
  simp only [← M.K_eq] at hBm
  obtain ⟨A, hA⟩ := M.positivity.regressor_bdd
  have hnn : ∀ N, 0 ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j) := fun N =>
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => mul_nonneg (hrS0 N k hk l hl)
      (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun N => lt_of_lt_of_le hb (hnn N), fun b hb => ?_⟩
  set ε0 := b / 32
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds Q hε0))
  set r := ∑ m ∈ s1, ‖freqPt D.L m‖
  have hR1 : ∀ m ∈ s1, ‖freqPt D.L m‖ ≤ r := fun m hm =>
    Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hm
  have htail : ∀ T : Finset (Fin d → ℤ), (∀ m ∈ T, r < ‖freqPt D.L m‖) → ∑ m ∈ T, q m < 2 * ε0 := by
    intro T hT
    have hdisj : Disjoint s1 T := by
      rw [Finset.disjoint_left]
      intro m hm hmT
      exact absurd (hR1 m hm) (not_le.2 (hT m hmT))
    have e1 := hs1 (s1 ∪ T) Finset.subset_union_left
    have e2 := hs1 s1 le_rfl
    rw [Real.dist_eq, Finset.sum_union hdisj] at e1
    rw [Real.dist_eq] at e2
    have := abs_lt.1 e1
    have := abs_lt.1 e2
    linarith
  have hfar_row : ∀ N k, ∑ l ∈ D.K N, (if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0) ≤
      2 * ε0 + (D.K N).card * E N := by
    intro N k
    rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc' : (((D.K N).filter fun l => r < ‖freqPt D.L (l - k)‖).card : ℝ) ≤ (D.K N).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h1 := htail (((D.K N).filter fun l => r < ‖freqPt D.L (l - k)‖).image fun l => l - k) fun m hm => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hl).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    have := mul_le_mul_of_nonneg_right hc' (hE0 N)
    linarith
  have hfar_col : ∀ N l, ∑ k ∈ D.K N, (if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0) ≤
      2 * ε0 + (D.K N).card * E N := by
    intro N l
    rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc' : (((D.K N).filter fun k => r < ‖freqPt D.L (l - k)‖).card : ℝ) ≤ (D.K N).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h1 := htail (((D.K N).filter fun k => r < ‖freqPt D.L (l - k)‖).image fun k => l - k) fun m hm => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm; exact (Finset.mem_filter.1 hk).2
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    have := mul_le_mul_of_nonneg_right hc' (hE0 N)
    linarith
  set Bm' := max Bm 0
  have hBm' : 0 ≤ Bm' := le_max_right _ _
  set η := min 1 (b / (8 * (Bm' + 1) * (Q + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηb : η * (Bm' * (Q + 1)) ≤ b / 8 := by
    have h1 : η ≤ b / (8 * (Bm' + 1) * (Q + 1)) := min_le_right _ _
    calc η * (Bm' * (Q + 1)) ≤ b / (8 * (Bm' + 1) * (Q + 1)) * ((Bm' + 1) * (Q + 1)) :=
          mul_le_mul h1 (by nlinarith) (by positivity) (by positivity)
      _ = b / 8 := by field_simp
  obtain ⟨ρ, h1, hh1, Hr⟩ := hreg j η hη r
  set ρ' := max ρ 0
  set Cb := (ρ' * D.L / π + 1) ^ d
  have hball : Tendsto (fun N => Cb * (4 * A ^ 2) * (Q + 1) / gramDiag (D.K N) (D.a N) j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDt
  filter_upwards [M.h_eventually_le hh0, M.h_eventually_le hh1, M.h_eventually_le one_pos,
    hEt.eventually (gt_mem_nhds (lt_min one_pos hε0)), hBm, hball.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < b / 4)), hDt.eventually_gt_atTop 0] with N hN0 hN1 hN11 hEN hBN hbN hDN
  set Dj := gramDiag (D.K N) (D.a N) j
  set EK := ((D.K N).card : ℝ) * E N
  have hEK : EK < min 1 ε0 := lt_of_le_of_lt (hEle N hN11) hEN
  have hEK1 : EK ≤ 1 := hEK.le.trans (min_le_left _ _)
  have hEKe : EK ≤ ε0 := hEK.le.trans (min_le_right _ _)
  have hEK0 : 0 ≤ EK := mul_nonneg (by positivity) (hE0 N)
  -- the pointwise bound
  set F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => if r < ‖freqPt D.L (l - k)‖ then q (l - k) + E N else 0
  set g2 : (Fin d → ℤ) → ℝ := fun k => if ρ ≤ ‖freqPt D.L k‖ then η ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) / Dj
    else 0
  set g3 : (Fin d → ℤ) → ℝ := fun k => if ‖freqPt D.L k‖ < ρ then 4 * A ^ 2 / Dj else 0
  have hg2 : ∀ k, 0 ≤ g2 k := fun k => by simp only [g2]; split_ifs <;> positivity
  have hg3 : ∀ k, 0 ≤ g3 k := fun k => by simp only [g3]; split_ifs <;> positivity
  have hF0 : ∀ k l, 0 ≤ F k l := fun k l => by simp only [F]; split_ifs <;> linarith [hq0 (l - k), hE0 N]
  have hpt : ∀ k ∈ D.K N, ∀ l ∈ D.K N, rSq (D.S f N) (D.w N) k l * ((D.a N k j - D.a N l j) ^ 2 / Dj) ≤
      F k l * (2 * D.a N k j ^ 2 / Dj) + F k l * (2 * D.a N l j ^ 2 / Dj) +
        (q (l - k) + E N) * g2 k + (q (l - k) + E N) * g3 k := by
    intro k hk l hl
    have hs0 := hrS0 N k hk l hl
    have hs := hrq N hN0 k hk l hl
    have hX0 : 0 ≤ (D.a N k j - D.a N l j) ^ 2 / Dj := div_nonneg (sq_nonneg _) hDN.le
    have hqE : 0 ≤ q (l - k) + E N := add_nonneg (hq0 _) (hE0 N)
    have h2 := mul_nonneg hqE (hg2 k)
    have h3 := mul_nonneg hqE (hg3 k)
    by_cases hfar : r < ‖freqPt D.L (l - k)‖
    · have hFk : F k l = q (l - k) + E N := by simp only [F, hfar, ↓reduceIte]
      rw [hFk]
      have hsq : (D.a N k j - D.a N l j) ^ 2 / Dj ≤ 2 * D.a N k j ^ 2 / Dj + 2 * D.a N l j ^ 2 / Dj := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (D.a N k j + D.a N l j)]) hDN.le
      have := mul_le_mul hs hsq hX0 hqE
      nlinarith
    · have hFk : F k l = 0 := by simp only [F, hfar, ↓reduceIte]
      rw [hFk, zero_mul, zero_mul, zero_add, zero_add]
      push Not at hfar
      by_cases hk2 : ρ ≤ ‖freqPt D.L k‖
      · have hg : g2 k = η ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) / Dj := by simp only [g2, hk2, ↓reduceIte]
        have hd := Hr N hN1 k hk l hl hk2 hfar
        have hsq : (D.a N k j - D.a N l j) ^ 2 ≤ η ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) := by
          rw [← sq_mul_rpow_neg (norm_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        have hsq' : (D.a N k j - D.a N l j) ^ 2 / Dj ≤ g2 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
      · push Not at hk2
        have hg : g3 k = 4 * A ^ 2 / Dj := by simp only [g3, hk2, ↓reduceIte]
        have hak := hA N k hk j
        have hal := hA N l hl j
        have hsq : (D.a N k j - D.a N l j) ^ 2 ≤ 4 * A ^ 2 := by
          have : |D.a N k j - D.a N l j| ≤ 2 * A := (abs_sub _ _).trans (by linarith)
          nlinarith [abs_nonneg (D.a N k j - D.a N l j), sq_abs (D.a N k j - D.a N l j)]
        have hsq' : (D.a N k j - D.a N l j) ^ 2 / Dj ≤ g3 k := by
          rw [hg]; exact div_le_div_of_nonneg_right hsq hDN.le
        have := mul_le_mul hs hsq' hX0 hqE
        linarith
  have hS := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hpt k hk l hl
  simp only [Finset.sum_add_distrib] at hS
  -- the four sums
  have hmass : ∑ k ∈ D.K N, D.a N k j ^ 2 / Dj = 1 := by
    rw [← Finset.sum_div]; exact div_self hDN.ne'
  have s1b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, F k l * (2 * D.a N k j ^ 2 / Dj) ≤ 2 * (2 * ε0 + EK) := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, F k l) * (2 * D.a N k j ^ 2 / Dj) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (2 * ε0 + EK) * (2 * D.a N k j ^ 2 / Dj) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfar_row N k) (by positivity)
      _ = 2 * (2 * ε0 + EK) * ∑ k ∈ D.K N, D.a N k j ^ 2 / Dj := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s2b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, F k l * (2 * D.a N l j ^ 2 / Dj) ≤ 2 * (2 * ε0 + EK) := by
    rw [Finset.sum_comm]
    calc _ = ∑ l ∈ D.K N, (∑ k ∈ D.K N, F k l) * (2 * D.a N l j ^ 2 / Dj) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ l ∈ D.K N, (2 * ε0 + EK) * (2 * D.a N l j ^ 2 / Dj) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hfar_col N l) (by positivity)
      _ = 2 * (2 * ε0 + EK) * ∑ l ∈ D.K N, D.a N l j ^ 2 / Dj := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hmass, mul_one]
  have s3b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, (q (l - k) + E N) * g2 k ≤ η * (Bm' * (Q + 1)) := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, (q (l - k) + E N)) * g2 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (Q + 1) * (η ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) / Dj) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul ((hrow N k).trans (add_le_add (le_refl Q) hEK1)) ?_ (hg2 k)
            (by positivity)
          simp only [g2]; split_ifs
          · exact le_rfl
          · positivity
      _ = (Q + 1) * η ^ 2 / Dj * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Q + 1) * η ^ 2 / Dj * (Bm' * Dj) :=
          mul_le_mul_of_nonneg_left (hBN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDN.le))
            (by positivity)
      _ = η ^ 2 * (Bm' * (Q + 1)) := by field_simp
      _ ≤ η * (Bm' * (Q + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
  have s4b : ∑ k ∈ D.K N, ∑ l ∈ D.K N, (q (l - k) + E N) * g3 k ≤ Cb * (4 * A ^ 2) * (Q + 1) / Dj := by
    calc _ = ∑ k ∈ D.K N, (∑ l ∈ D.K N, (q (l - k) + E N)) * g3 k := by simp only [Finset.sum_mul]
      _ ≤ ∑ k ∈ D.K N, (Q + 1) * g3 k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right ((hrow N k).trans (add_le_add (le_refl Q) hEK1)) (hg3 k)
      _ = (Q + 1) * ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), 4 * A ^ 2 / Dj := by
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ = (Q + 1) * ((((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) * (4 * A ^ 2 / Dj)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q + 1) * (Cb * (4 * A ^ 2 / Dj)) := by
          have hcard : (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) ≤ Cb :=
            TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
              ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
          have h4 : 0 ≤ 4 * A ^ 2 / Dj := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard h4) (by positivity)
      _ = _ := by ring
  have h12 : 4 * (2 * ε0 + EK) ≤ 12 * ε0 := by linarith
  have hε0b : 12 * ε0 = 3 * b / 8 := by simp only [ε0]; ring
  calc _ ≤ _ := hS
    _ ≤ 2 * (2 * ε0 + EK) + 2 * (2 * ε0 + EK) + η * (Bm' * (Q + 1)) + Cb * (4 * A ^ 2) * (Q + 1) / Dj := by
        gcongr
    _ < b := by linarith

/-- **Step 2, the symmetric term, for any `J`**: `∑_{k,ℓ} |r_{kℓ}|² (u_t(k) - u_t(ℓ))² → 0`, from the lower rates
of `D_N`, `H̃_N → G_c` and the slow variation of the regressors. -/
theorem step2_symm_J (hr : DiagRate D γ)
    (hG : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))) (hreg : RegSlow D γ)
    (t : Fin (J + 1) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hev⟩ := uW_sub_sq_le_sum M.gram_posDef (M.diag_tendsto_of_rate hr) hG t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j)) atTop (𝓝 (∑ _j : Fin (J + 1), C * 0)) :=
    tendsto_finsetSum _ fun j _ => (M.symm_a_tendsto hr hreg j).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  have hrS0 : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, 0 ≤ rSq (D.S f N) (D.w N) k l := by
    intro N k hk l hl
    unfold rSq
    have := M.positivity.var_pos N k hk
    have := M.positivity.var_pos N l hl
    positivity
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (hrS0 N k hk l hl) (sq_nonneg _)) ?_ hlim
  filter_upwards [hev] with N hN
  calc _ ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
        (C * ∑ j, (D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hN k l) (hrS0 N k hk l hl)
    _ = ∑ k ∈ D.K N, ∑ l ∈ D.K N, ∑ j, C * (rSq (D.S f N) (D.w N) k l *
          ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k ∈ D.K N, ∑ j, ∑ l ∈ D.K N, C * (rSq (D.S f N) (D.w N) k l *
          ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k ∈ D.K N, ∑ l ∈ D.K N, C * (rSq (D.S f N) (D.w N) k l *
          ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j)) := Finset.sum_comm
    _ = ∑ j, C * ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
          ((D.a N k j - D.a N l j) ^ 2 / gramDiag (D.K N) (D.a N) j) := by
        simp only [Finset.mul_sum]

end Microergodic.GridModelPaper

namespace Microergodic

variable {d J : ℕ}

/-- **The inputs of Theorem 5(a) still assumed for `J ≥ 1`, all about the regressors `a^h_j`**: the lower rates of
`D_{N,jj}` for `j ≥ 1`, the Riemann-sum limit `H̃_N → G_c` and the slow variation `RegSlow` (all three are
consequences of the paper's smoothing lemma `a^h_j(k) = |k|^{-γ_j} g_j(hk) + o(|k|^{-γ_j})`). -/
structure GridRegJ (D : GridDesign d J) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop where
  diag_rate_pos : ∀ j, j ≠ 0 → ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  reg_slow : RegSlow D γ

/-- The model and `GridRegJ` give `GridRestJ2` (`step2_symm` proved). -/
theorem GridRegJ.toRestJ2 {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (A : GridRegJ D e β γ) : GridRestJ2 D f μ e β γ where
  diag_rate_pos := A.diag_rate_pos
  normGram_tendsto := A.normGram_tendsto
  step2_symm := M.step2_symm_J (M.diagRate_of_pos A.diag_rate_pos) A.normGram_tendsto A.reg_slow

/-- **Theorem 5(a) for any `J`** from the model and `GridRegJ` (inputs on the regressors only). -/
theorem thm_grid_a_J_reg (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (A : GridRegJ D e β γ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_J_model2 D f μ e β γ γR M (A.toRestJ2 M) ξ hξ hY

end Microergodic

namespace MLEJets.Bridge.MaternGrid

open Real MLEJets.Bridge Microergodic GaussianLean.Poisson

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]

/-- **The range pilot for `d = 4`**, from `GridRegJ` (regressor inputs only). -/
theorem matern_range_pilot_d4_reg (hd : d = 4)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRegJ (P.compDesign1 L K₀ c χ) eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => (Real.sqrt (Real.log (1 / P.h N)))⁻¹) :=
  P.matern_range_pilot_d4' hd hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ2 (P.gridModel_matern_J1 (by omega) (by omega) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid))
    ξ hξ

/-- **The range pilot for `5 ≤ d ≤ 7`**, from `GridRegJ` (regressor inputs only). -/
theorem matern_range_pilot_d5_reg (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRegJ (P.compDesign1 L K₀ c χ) eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => P.h N ^ ((d : ℝ) / 2 - 2)) :=
  P.matern_range_pilot_d5' hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ2 (P.gridModel_matern_J1 (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid)) ξ hξ

/-- **The `log C` pilot** with two basis functions, from `GridRegJ` (regressor inputs only). -/
theorem matern_logC_pilot_J1_reg (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRegJ (P.compDesign1 L K₀ c χ) eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.h N ^ ((d : ℝ) / 2))⁻¹ *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).1 - P.ϑ0.ofLp 0)) 1 :=
  P.matern_logC_pilot_J1' hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ2 (P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid)) ξ hξ

end MaternParams

end MLEJets.Bridge.MaternGrid
