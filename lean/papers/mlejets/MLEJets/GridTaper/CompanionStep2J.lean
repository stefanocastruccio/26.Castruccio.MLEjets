import MLEJets.GridTaper.CompanionLocStatJ
/-!
# Companion `thm:grid`(a) for any `J`: `step2_complete` and `step2_conj` from the Gram inputs
(companion paper: `proofs.tex`, proof of `thm:clt`, Step 2, items 3 and 4; `appendix.tex`, Section `app:grid`)

For `J ≥ 1` the weights `u_t(k) = tᵀD^{1/2}H⁻¹a(k)` are no longer constant. Both Step-2 limits are weighted averages
`∑_k u_t(k)² X_N(k)` with `X_N` bounded and small off a set of bad frequencies (a fixed ball and the boundary
layer). The proofs:

* `uW_sq_le_sum` (general): `u_t(k)² ≤ C ∑_j a_j(k)²/D_{N,jj}` eventually, from `H̃_N → G ≻ 0` and `D_{N,jj} → ∞`;
* `wsum_tendsto_of_good` (general): `∑_k w_N(k)X_N(k) → 0` for weights of bounded mass with vanishing mass on the
  bad sets, `X_N` bounded and `≤ ε` on the good set;
* `bad_a_tendsto`: `∑_{k bad} a_j(k)²/D_{N,jj} → 0`, from (C1), the lower rate of `D_{N,jj}` and the library
  `layer_ratio_tendsto` (Lemma `lem:noconc`);
* **`step2_complete_J`**: the weighted completion (`wavg_complete_tendsto`, `hloc_of_locSlow_J`, `locSlow_gE_J`,
  `hasSum_rhoTJ`);
* **`step2_conj_J`**: `|p_{kℓ}|² ≤ q(k+ℓ) + O(h^{2M})`, `|k+ℓ| ≥ a k_1` on the half lattice
  (`coord_le_norm_add`), and small first coordinates lie in the boundary layer (`mem_bdryLayer_of_coord`).

Both need only the lower rates `diag_rate` and the Riemann-sum limit `normGram_tendsto`.
-/

open MeasureTheory Filter Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real Topology

noncomputable section

namespace Microergodic.CompanionLoc

section general

variable {ι : Type*} {p : ℕ}

/-- **`u_t(k)² ≤ C ∑_j a_j(k)²/D_{jj}`** eventually, from `D_{N,jj} → ∞` and `H̃_N → G ≻ 0`. -/
theorem uW_sq_le_sum {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)) (t : Fin p → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ k,
      uW (K N) (a N) t k ^ 2 ≤ C * ∑ j, a N k j ^ 2 / gramDiag (K N) (a N) j := by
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
    hdet.eventually_ne hGu.ne_zero, hy.eventually (Metric.ball_mem_nhds _ one_pos)] with N hDN hN hyN k
  have hyb : ∀ j, |y N j| ≤ Y := fun j => by
    have h1 : ‖y N - G⁻¹ *ᵥ t‖ < 1 := by rwa [dist_eq_norm] at hyN
    have h3 : ‖y N j‖ ≤ ‖y N‖ := norm_le_pi_norm (y N) j
    have h4 := norm_sub_norm_le (y N) (G⁻¹ *ᵥ t)
    rw [← Real.norm_eq_abs]; simp only [Y]; linarith
  have hHN := isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)
  have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
    rw [transpose_nonsing_inv, normGram_transpose]
  set x : Fin p → ℝ := fun j => (Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * |a N k j|
  have hx0 : ∀ j, 0 ≤ x j := fun j => by positivity
  have hU : |uW (K N) (a N) t k| ≤ ∑ j, Y * x j := by
    rw [uW_eq_normGram _ _ hDN hHN, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hyb j) (hx0 j)
  have hxsq : ∀ j, x j ^ 2 = a N k j ^ 2 / gramDiag (K N) (a N) j := fun j => by
    simp only [x]
    rw [mul_pow, inv_pow, Real.sq_sqrt (hDN j).le, sq_abs, div_eq_inv_mul]
  calc uW (K N) (a N) t k ^ 2 = |uW (K N) (a N) t k| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ j, Y * x j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
    _ = Y ^ 2 * (∑ j, x j) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ Y ^ 2 * (p * ∑ j, x j ^ 2) := by
        gcongr
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    _ = Y ^ 2 * p * ∑ j, a N k j ^ 2 / gramDiag (K N) (a N) j := by simp only [hxsq]; ring

/-- **Weighted averages with vanishing bad mass**: `∑_k w_N(k) X_N(k) → 0` when the weights have bounded total mass
and vanishing mass on the bad sets, and `0 ≤ X_N ≤ B` with `X_N ≤ ε` off the bad set of a parameter `r(ε)`. -/
theorem wsum_tendsto_of_good (K : ℕ → Finset ι) (Bad : ℝ → ℕ → ι → Prop) [∀ r N, DecidablePred (Bad r N)]
    (w X : ℕ → ι → ℝ)
    (hw0 : ∀ N k, 0 ≤ w N k) {W B : ℝ} (hW : ∀ᶠ N in atTop, ∑ k ∈ K N, w N k ≤ W)
    (hX : ∀ᶠ N in atTop, ∀ k ∈ K N, 0 ≤ X N k ∧ X N k ≤ B)
    (hgood : ∀ ε > 0, ∃ r, ∀ᶠ N in atTop, ∀ k ∈ K N, ¬ Bad r N k → X N k ≤ ε)
    (hbad : ∀ r, Tendsto (fun N => ∑ k ∈ K N, if Bad r N k then w N k else 0) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, w N k * X N k) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hX] with N hN
    exact lt_of_lt_of_le hb (Finset.sum_nonneg fun k hk => mul_nonneg (hw0 N k) (hN k hk).1)
  set W' := max W 0
  set B' := max B 0
  have hW' : 0 ≤ W' := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  set ε := b / (2 * (W' + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr⟩ := hgood ε hε
  filter_upwards [hW, hX, hr, (hbad r).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < b / (2 * (B' + 1))))]
    with N hWN hXN hrN hbN
  have hpt : ∀ k ∈ K N, w N k * X N k ≤ ε * w N k + B' * (if Bad r N k then w N k else 0) := by
    intro k hk
    have hw := hw0 N k
    by_cases hb : Bad r N k
    · simp only [hb, ↓reduceIte]
      have := (hXN k hk).2
      have : X N k ≤ B' := this.trans (le_max_left _ _)
      nlinarith
    · simp only [hb, ↓reduceIte, mul_zero, add_zero]
      have := hrN k hk hb
      nlinarith
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have h0 : 0 ≤ ∑ k ∈ K N, if Bad r N k then w N k else 0 :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw0 N k]
  have h1 : ε * ∑ k ∈ K N, w N k ≤ ε * W' := mul_le_mul_of_nonneg_left (hWN.trans (le_max_left _ _)) hε.le
  have h2 : B' * (∑ k ∈ K N, if Bad r N k then w N k else 0) ≤ B' * (b / (2 * (B' + 1))) :=
    mul_le_mul_of_nonneg_left hbN.le hB'
  have h3 : ε * W' < b / 2 := by
    simp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have h4 : B' * (b / (2 * (B' + 1))) < b / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end general

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

omit M in
lemma abs_mul_abs_mul_le {x y p B : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ B) :
    |x| * |y| * p ≤ (x ^ 2 * B + y ^ 2 * B) / 2 := by
  have hab : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hB0 : 0 ≤ B := hp0.trans hp
  calc |x| * |y| * p ≤ |x| * |y| * B := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (x ^ 2 + y ^ 2) / 2 * B := mul_le_mul_of_nonneg_right hab hB0
    _ = _ := by ring

omit M in
lemma sum_sum_sym {ι : Type*} (K : Finset ι) (u : ι → ℝ) (B : ι → ι → ℝ) (hB : ∀ k l, B k l = B l k) :
    ∑ k ∈ K, ∑ l ∈ K, (u k ^ 2 * B k l + u l ^ 2 * B l k) / 2 = ∑ k ∈ K, u k ^ 2 * ∑ l ∈ K, B k l := by
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => u l ^ 2 * B l k / 2), ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma pSq_nonneg_J (N : ℕ) (k : Fin d → ℤ) (hk : k ∈ D.K N) (l : Fin d → ℤ) (hl : l ∈ D.K N) :
    0 ≤ pSq (D.S f N) (D.w N) k l := by
  unfold pSq
  have := M.positivity.var_pos N k hk
  have := M.positivity.var_pos N l hl
  positivity

/-- The lower rates of `D_{N,jj}` (the `diag_rate` field of `GridAnalyticInputsF`). -/
def DiagRate (D : GridDesign d J) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∀ j, ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j

omit M in
lemma diagRate_of_pos (M : GridModelPaper D f μ e β γ γR) (h : ∀ j, j ≠ 0 → ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j) :
    DiagRate D γ := fun j => by
  by_cases hj : j = 0
  · subst hj; exact M.diag_rate_zero
  · exact h j hj

/-- `D_{N,jj} → ∞` from the lower rates. -/
theorem diag_tendsto_of_rate (hr : DiagRate D γ) (j : Fin (J + 1)) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop := by
  obtain ⟨c, hc, hev⟩ := hr j
  refine tendsto_atTop_mono' atTop hev (Tendsto.const_mul_atTop hc ?_)
  by_cases hj : γ j < d / 2
  · simp only [hj, ite_true]
    exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp M.h_nhdsGT
  · simp only [hj, ite_false, one_div]
    have : Tendsto (fun N => (D.h N)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    exact Real.tendsto_log_atTop.comp this

/-- The lower rate in the envelope form of the library: `c · envRate(d, γ_j, cπ/h) ≤ D_{N,jj}`. -/
theorem envRate_le (hr : DiagRate D γ) (j : Fin (J + 1)) : ∃ c > 0, ∀ᶠ N in atTop,
    c * envRate d (γ j) (D.c * π / D.h N) ≤ gramDiag (D.K N) (D.a N) j := by
  obtain ⟨c0, hc0, hev⟩ := hr j
  have hc := M.design.c_pos
  have hcp : 0 < D.c * π := mul_pos hc Real.pi_pos
  by_cases hj : γ j < d / 2
  · have h2 : 2 * γ j < d := by linarith
    refine ⟨c0 / (D.c * π) ^ ((d : ℝ) - 2 * γ j), by positivity, ?_⟩
    filter_upwards [hev] with N hN
    have hh := M.design.h_pos N
    simp only [hj, ite_true] at hN
    simp only [envRate, h2, ite_true]
    have e : (D.c * π / D.h N) ^ ((d : ℝ) - 2 * γ j) =
        (D.c * π) ^ ((d : ℝ) - 2 * γ j) * D.h N ^ (2 * γ j - d) := by
      rw [Real.div_rpow hcp.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le, neg_sub]
    rw [e]
    have : (0 : ℝ) < (D.c * π) ^ ((d : ℝ) - 2 * γ j) := by positivity
    calc c0 / (D.c * π) ^ ((d : ℝ) - 2 * γ j) * ((D.c * π) ^ ((d : ℝ) - 2 * γ j) * D.h N ^ (2 * γ j - d))
        = c0 * D.h N ^ (2 * γ j - d) := by field_simp
      _ ≤ _ := hN
  · have h2 : ¬ 2 * γ j < d := by intro h; exact hj (by linarith)
    refine ⟨c0 / 2, by positivity, ?_⟩
    have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
      have : Tendsto (fun N => (D.h N)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
      exact (Real.tendsto_log_atTop.comp this).congr fun N => by simp [one_div]
    filter_upwards [hev, hlog.eventually_ge_atTop |Real.log (D.c * π)|] with N hN hL
    have hh := M.design.h_pos N
    simp only [hj, ite_false] at hN
    simp only [envRate, h2, ite_false]
    have e : Real.log (D.c * π / D.h N) = Real.log (D.c * π) + Real.log (1 / D.h N) := by
      rw [← Real.log_mul hcp.ne' (by positivity), mul_one_div]
    rw [e]
    have := le_abs_self (Real.log (D.c * π))
    nlinarith

/-- `a_j(k)² ≤ C²|k|^{-2γ_j}` on `𝒦_N` ((C1)). -/
lemma a_sq_le : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, D.a N k j ^ 2 ≤ C ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) := by
  obtain ⟨C, hC⟩ := M.C1
  refine ⟨C, fun N k hk j => ?_⟩
  rw [← sq_mul_rpow_neg (norm_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC N k hk j) 2

/-- **The regressor mass on the bad frequencies vanishes**: `∑_{k bad} a_j(k)²/D_{N,jj} → 0`, the bad frequencies
being a fixed ball and the boundary layer of width `r` (Lemma `lem:noconc`). -/
theorem bad_a_tendsto (hr : DiagRate D γ) (j : Fin (J + 1)) (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, if (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then
      D.a N k j ^ 2 / gramDiag (D.K N) (D.a N) j else 0) atTop (𝓝 0) := by
  classical
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  obtain ⟨C, hC⟩ := M.a_sq_le
  obtain ⟨A, hA⟩ := M.positivity.regressor_bdd
  have hDt := M.diag_tendsto_of_rate hr j
  have hR : Tendsto (fun N => D.c * π / D.h N) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    simpa [div_eq_mul_inv] using this.const_mul_atTop (mul_pos hc Real.pi_pos)
  have hlay := layer_ratio_tendsto M.d_pos hL M.design.K0_pos (M.gamma_nonneg j)
    (by have := M.gamma_le j; linarith) hR (M.envRate_le hr j) r
  simp only [← M.K_eq] at hlay
  set ρ' := max ρ 0
  set Cb := (ρ' * D.L / π + 1) ^ d
  have hball : Tendsto (fun N => Cb * A ^ 2 / gramDiag (D.K N) (D.a N) j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDt
  have hlim := hball.add (hlay.const_mul (C ^ 2))
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k _ => ?_) ?_ hlim
  · split_ifs
    · exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
  filter_upwards [hDt.eventually_gt_atTop 0] with N hDN
  set Dj := gramDiag (D.K N) (D.a N) j
  set g : (Fin d → ℤ) → ℝ := fun k => D.a N k j ^ 2 / Dj
  have hg0 : ∀ k, 0 ≤ g k := fun k => div_nonneg (sq_nonneg _) hDN.le
  -- split the indicator into the ball and the layer
  have hsplit : ∀ k ∈ D.K N, (if (‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then g k else 0) ≤
      (if ‖freqPt D.L k‖ < ρ then g k else 0) +
        (if k ∈ bdryLayer (2 * π / D.L) (D.K N) r then g k else 0) := by
    intro k _
    by_cases h1 : ‖freqPt D.L k‖ < ρ <;> by_cases h2 : k ∈ bdryLayer (2 * π / D.L) (D.K N) r <;>
      simp [h1, h2, hg0 k]
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  refine add_le_add ?_ ?_
  · have hcard : (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) ≤ Cb :=
      TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
        ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
    calc ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), g k
        ≤ ∑ _k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ), A ^ 2 / Dj := by
          refine Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ hDN.le
          have := hA N k (Finset.mem_filter.1 hk).1 j
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (((D.K N).filter fun k => ‖freqPt D.L k‖ < ρ).card : ℝ) * (A ^ 2 / Dj) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cb * (A ^ 2 / Dj) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cb * A ^ 2 / Dj := by ring
  · have hsub : (D.K N).filter (fun k => k ∈ bdryLayer (2 * π / D.L) (D.K N) r) =
        bdryLayer (2 * π / D.L) (D.K N) r := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk => bdryLayer_subset _ _ _ hk
    rw [hsub, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ hDN.le
    exact hC N k (bdryLayer_subset _ _ _ hk) j

/-- **The weight mass on the bad frequencies vanishes**: `∑_{k bad} u_t(k)² → 0`. -/
theorem bad_uW_tendsto (hr : DiagRate D γ)
    (hG : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))) (t : Fin (J + 1) → ℝ)
    (ρ r : ℝ) :
    Tendsto (fun N => ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r), uW (D.K N) (D.a N) t k ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hev⟩ := uW_sq_le_sum M.gram_posDef (M.diag_tendsto_of_rate hr) hG t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ D.K N, if (‖freqPt D.L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / D.L) (D.K N) r) then D.a N k j ^ 2 / gramDiag (D.K N) (D.a N) j else 0)
      atTop (𝓝 (∑ _j : Fin (J + 1), C * 0)) :=
    tendsto_finsetSum _ fun j _ => (M.bad_a_tendsto hr j ρ r).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hlim
  filter_upwards [hev] with N hN
  calc _ ≤ ∑ k ∈ (D.K N).filter (fun k => ‖freqPt D.L k‖ < ρ ∨ k ∈ bdryLayer (2 * π / D.L) (D.K N) r),
        C * ∑ j, D.a N k j ^ 2 / gramDiag (D.K N) (D.a N) j := Finset.sum_le_sum fun k _ => hN k
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

/-- **Step 2, completing the lattice, for any `J`**: `∑_k u_t(k)² |∑_ℓ |r_{kℓ}|² - κ_χ| → 0`, from the lower rates
of `D_N` and `H̃_N → G_c`. -/
theorem step2_complete_J (hr : DiagRate D γ)
    (hG : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))) (t : Fin (J + 1) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0) := by
  have hS := tendsto_sum_uW_sq' M.gram_posDef (M.diag_tendsto_of_rate hr) hG t
  exact M.wavg_complete_tendsto (rhoTJ D) M.hasSum_rhoTJ (M.hloc_of_locSlow_J M.locSlow_gE_J)
    (fun N k => uW (D.K N) (D.a N) t k ^ 2) (fun _ _ => sq_nonneg _)
    ((hS.eventually (gt_mem_nhds (lt_add_one _))).mono fun N h => h.le)
    (fun ρ r => M.bad_uW_tendsto hr hG t ρ r)

/-- **Step 2, the conjugate terms, for any `J`**: `∑_{k,ℓ} |u_t(k)||u_t(ℓ)||p_{kℓ}|² → 0`, from the lower rates of
`D_N` and `H̃_N → G_c`. -/
theorem step2_conj_J (hr : DiagRate D γ)
    (hG : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))) (t : Fin (J + 1) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0) := by
  classical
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
  have hS := tendsto_sum_uW_sq' M.gram_posDef (M.diag_tendsto_of_rate hr) hG t
  have hlim : Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 * X N k) atTop (𝓝 0) := by
    refine wsum_tendsto_of_good D.K (fun r N k => ‖freqPt D.L k‖ < r ∨ k ∈ bdryLayer a (D.K N) r)
      (fun N k => uW (D.K N) (D.a N) t k ^ 2) X (fun _ _ => sq_nonneg _)
      (W := t ⬝ᵥ ((gridGc e β γ D.c)⁻¹ *ᵥ t) + 1) (B := Q + 2 * C ^ 2 * (D.c * D.L + 1) ^ d)
      ((hS.eventually (gt_mem_nhds (lt_add_one _))).mono fun N h => h.le) ?_ ?_ ?_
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
      simpa only [Finset.sum_filter] using M.bad_uW_tendsto hr hG t r r
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (by positivity) (M.pSq_nonneg_J N k hk l hl)) ?_ hlim
  filter_upwards [M.h_eventually_le hh0] with N hN
  calc ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| * |uW (D.K N) (D.a N) t l| *
        pSq (D.S f N) (D.w N) k l
      ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, (uW (D.K N) (D.a N) t k ^ 2 * (q (k + l) + E N) +
          uW (D.K N) (D.a N) t l ^ 2 * (q (l + k) + E N)) / 2 :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => by
          rw [add_comm l k]
          exact abs_mul_abs_mul_le (M.pSq_nonneg_J N k hk l hl) (hpq N hN k hk l hl)
    _ = ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 * X N k :=
        sum_sum_sym (D.K N) _ (fun k l => q (k + l) + E N) fun k l => by simp only [add_comm k l]

end Microergodic.GridModelPaper
