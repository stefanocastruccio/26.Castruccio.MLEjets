import MLEJets.GridTaper.ClosedformA2Close
import MLEJets.Skeleton.Part3
import GaussianLean.Matrices.DecoupledInverse

/-!
# `cor:closedform` (a2): the bound `(Ĩ_h⁻¹)_{jj}` with the other coordinates estimated (decoupling)

Paper: `sections/part1.tex:96` and the proof of `cor:closedform`(a) (`supp/part3.tex:961-977`): the boundary
coefficient `μ_J` "decouples from the coordinates `θ_j` with `γ_j < d/2`": `|s_j| ≤ Cm_{γ_j}`, `|s_J| ≤ Cm_{d/2}`,
so `|Ĩ_{h,jJ}| = O(h^{γ_j-d/2})`, while `Ĩ_{h,jj} ≥ ch^{2γ_j-d}` and `Ĩ_{h,JJ} ≥ c log(1/h)` (first part of
`ass:C`); hence `Γ_{jJ} = 0`, `(Γ⁻¹)_{JJ} = 1` and the bound is `Ĩ_{h,JJ}⁻¹{1+o(1)}`.

* `whMat`: the full Whittle information matrix `Ĩ_{h,ik} = V/(2(2π)^d) ∫_{C_h} s_i s_k` of the linear jet model
  (`whMat_self`: its diagonal is `whInfo`).
* `bk_decay`, `whSym_abs_bound`: `|b_k| ≤ B(1+|x|)^{-(2β+γ_k)}` and `|s_k| ≤ K(1+|ω|)^{-γ_k}` on `C_h`, every `k`.
* `whMat_cross_le`: `|Ĩ_{h,Jk}| ≤ C h^{γ_k-d/2}` for `γ_J = d/2`, `γ_k < d/2`.
* `whMat_gamma_col`: under `ass:C` (growth, `Δ_hĨ_hΔ_h → Γ`), `Γ_{kJ} = 0` for `k ≠ J`.
* **`whMat_inv_mul_tendsto`**: `(Ĩ_h⁻¹)_{JJ} · Ĩ_{h,JJ} → 1`.
* **`closedform_a2_general_whittle_inv`**: (a2) with the bound `(Ĩ_h⁻¹)_{JJ}`: `bnd/var → eff_tap`.

The hypotheses added to `closedform_a2_general_whittle` are exactly `ass:C` of the paper
(`supp/part3.tex:54-55`) for the Whittle information of the model: the growth `Ĩ_{h,kk} ≥ c·(h^{2γ_k-d}` or
`log(1/h))` (equivalent to `∫_{C_h}m_k² ≤ CĨ_{h,kk}`) and `Δ_hĨ_hΔ_h → Γ` positive definite.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson
open GaussianLean.DecoupledInverse

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The Whittle information matrix `Ĩ_{h,ik} = V/(2(2π)^d) ∫_{C_h} s_i s_k` (`V = |D|`). -/
noncomputable def whMat (D : GridDesign d J) (f : Freq d → ℝ) (V : ℝ) (N : ℕ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  fun i k => V / (2 * (2 * π) ^ d) * ∫ ω in whCell (D.h N), whSym D f i N ω * whSym D f k N ω

lemma whMat_self (V : ℝ) (N : ℕ) (j : Fin (J + 1)) : whMat D f V N j j = whInfo D f V j N := by
  simp only [whMat, whInfo, sq]

lemma whMat_comm (V : ℝ) (N : ℕ) (i k : Fin (J + 1)) : whMat D f V N i k = whMat D f V N k i := by
  simp only [whMat, mul_comm (whSym D f i N _)]

/-- `|b_k(x)| ≤ B(1+|x|)^{-(2β+γ_k)}` for every coordinate (the triangular `T` has no term below `k`). -/
theorem bk_decay (M : GridModelPaper D f μ e β γ γR) (k : Fin (J + 1)) :
    ∃ B, ∀ x : Freq d, |D.b k x| ≤ B * (1 + ‖x‖) ^ (-(2 * β + γ k)) := by
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  obtain ⟨T, C, hTd, hTl, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE0, hE⟩ := e_bound M
  have hβ : 0 ≤ β := by have := M.two_beta; have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  have hγk := M.gamma_nonneg k
  have hγkR : γ k < γR := lt_of_le_of_lt (M.gamma_le k) M.gammaR
  have key := abs_le_bracket_of_expansion (g := D.b k)
    (P := fun ω => ∑ i, T k i * jetTerm (e i) (2 * β + γ i) ω)
    (β := β + γ k / 2) (γR := γR - γ k) (M := Mb) (A := ∑ i, |T k i| * E) (C := C) (by linarith) (by linarith)
    (hMb k) (fun ω hω => by
      have h0 : 0 < ‖ω‖ := by linarith
      have e1 : -(2 * (β + γ k / 2)) = -(2 * β + γ k) := by ring
      rw [e1, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_assoc]
      rcases lt_or_ge i k with hik | hik
      · simp [hTl i k hik]
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_jetTerm_le (hE i) hω).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hE0
        exact Real.rpow_le_rpow_of_exponent_le hω (by linarith [M.gamma_mono.monotone hik]))
    (fun ω hω => by
      have := hexp k 0 (by norm_num) ω hω
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      convert this using 3; push_cast; ring)
  exact ⟨_, fun x => by
    have := key x
    convert this using 3; ring⟩

/-- **`|s_k| ≤ K(1+|ω|)^{-γ_k}`** on `C_h`, `h ≤ 1`, every coordinate `k`. -/
theorem whSym_abs_bound (M : GridModelPaper D f μ e β γ γR) (k : Fin (J + 1)) :
    ∃ K, ∀ N, D.h N ≤ 1 → ∀ ω ∈ whCell (D.h N), |whSym D f k N ω| ≤ K * (1 + ‖ω‖) ^ (-γ k) := by
  obtain ⟨B, hB⟩ := bk_decay M k
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  have hd1 : 1 ≤ d := M.d_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hβ : (d : ℝ) < 2 * β := M.two_beta
  have hγk := M.gamma_nonneg k
  set sb := 2 * β + γ k
  have hsb : (d : ℝ) < sb := by simp only [sb]; linarith
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans (hB 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  have hfb : ∀ x, |f x| ≤ c₂ * (1 + ‖x‖) ^ (-(2 * β)) := fun x => by
    rw [abs_of_pos (M.density.pos x)]; exact (hf x).2
  set B₁ := B + B * ((2 / π) ^ sb * (2 * √d * π) ^ sb) * zSum (d := d) sb
  refine ⟨B₁ / c₁, fun N hN1 ω hω => ?_⟩
  have hh := M.design.h_pos N
  set u := 1 + ‖ω‖
  have hu : 0 < u := by positivity
  have hnum : |foldE (D.h N) (D.b k) ω| ≤ B₁ * u ^ (-sb) := by
    have h1 := (fold_sub_le hh hsb (hB) hω).2
    have h2 := h_pow_le_cell hh hN1 (by linarith) hd1 hω (s := sb)
    rw [two_h_pow hh] at h1
    have hZ := zSum_nonneg (d := d) sb
    have h3 : B * ((2 / π) ^ sb * D.h N ^ sb) * zSum (d := d) sb ≤
        B * ((2 / π) ^ sb * (2 * √d * π) ^ sb) * zSum (d := d) sb * u ^ (-sb) := by
      have : (2 / π) ^ sb * D.h N ^ sb ≤ (2 / π) ^ sb * ((2 * √d * π) ^ sb * u ^ (-sb)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc B * ((2 / π) ^ sb * D.h N ^ sb) * zSum (d := d) sb
          ≤ B * ((2 / π) ^ sb * ((2 * √d * π) ^ sb * u ^ (-sb))) * zSum (d := d) sb := by gcongr
        _ = _ := by ring
    have := abs_sub_abs_le_abs_sub (foldE (D.h N) (D.b k) ω) (D.b k ω)
    simp only [B₁]
    nlinarith [hB ω]
  have hden : c₁ * u ^ (-(2 * β)) ≤ foldE (D.h N) f ω :=
    (hf ω).1.trans (fold_ge hh hβ hfb (fun x => (M.density.pos x).le) hω)
  have hc1u : 0 < c₁ * u ^ (-(2 * β)) := mul_pos hc₁ (Real.rpow_pos_of_pos hu _)
  unfold whSym
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hc1u hden), div_le_iff₀ (lt_of_lt_of_le hc1u hden)]
  have hB₁ : 0 ≤ B₁ := by simp only [B₁]; have := zSum_nonneg (d := d) sb; positivity
  calc |foldE (D.h N) (D.b k) ω| ≤ B₁ * u ^ (-sb) := hnum
    _ = B₁ / c₁ * u ^ (-γ k) * (c₁ * u ^ (-(2 * β))) := by
        simp only [sb]; rw [rpow_split hu]; field_simp
    _ ≤ B₁ / c₁ * u ^ (-γ k) * foldE (D.h N) f ω :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-- **Cross entries**: `|Ĩ_{h,Jk}| ≤ C h^{γ_k-d/2} = C (h^{2γ_k-d})^{1/2}` for `γ_J = d/2`, `γ_k < d/2`. -/
theorem whMat_cross_le (M : GridModelPaper D f μ e β γ γR) (V : ℝ) {j k : Fin (J + 1)} (hj : γ j = d / 2)
    (hk : γ k < d / 2) :
    ∃ C, ∀ᶠ N in atTop, |whMat D f V N j k| ≤ C * Real.sqrt (D.h N ^ (2 * γ k - d)) := by
  obtain ⟨Kj, hKj⟩ := whSym_abs_bound M j
  obtain ⟨Kk, hKk⟩ := whSym_abs_bound M k
  have hd : 0 < d := M.d_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγk := M.gamma_nonneg k
  set a := (d : ℝ) / 2 + γ k
  have ha : a < d := by simp only [a]; linarith
  set I1 := ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-a)
  set A := |V / (2 * (2 * π) ^ d)| * (|Kj| * |Kk|) * ((√d * π) ^ ((d : ℝ) - a) * I1)
  refine ⟨A, ?_⟩
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  have hh := M.design.h_pos N
  set R := √d * π / D.h N
  have hR : 0 < R := by positivity
  have hpt : ∀ᵐ ω ∂(volume.restrict (whCell (d := d) (D.h N))),
      ‖whSym D f j N ω * whSym D f k N ω‖ ≤ |Kj| * |Kk| * ‖ω‖ ^ (-a) := by
    filter_upwards [ae_restrict_mem (measurableSet_whCell _), ae_restrict_of_ae (ae_ne_zero_freq' hd)]
      with ω hω hω0
    have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω0
    have h1 := hKj N hN ω hω
    have h2 := hKk N hN ω hω
    rw [hj] at h1
    have hu1 : (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) ≤ ‖ω‖ ^ (-((d : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith)
    have hu2 : (1 + ‖ω‖) ^ (-γ k) ≤ ‖ω‖ ^ (-γ k) :=
      Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : ‖ω‖ ^ (-a) = ‖ω‖ ^ (-((d : ℝ) / 2)) * ‖ω‖ ^ (-γ k) := rpow_split hn
    rw [e1]
    have p1 : |whSym D f j N ω| ≤ |Kj| * ‖ω‖ ^ (-((d : ℝ) / 2)) :=
      h1.trans (mul_le_mul (le_abs_self _) hu1 (by positivity) (abs_nonneg _))
    have p2 : |whSym D f k N ω| ≤ |Kk| * ‖ω‖ ^ (-γ k) :=
      h2.trans (mul_le_mul (le_abs_self _) hu2 (by positivity) (abs_nonneg _))
    calc |whSym D f j N ω| * |whSym D f k N ω|
        ≤ (|Kj| * ‖ω‖ ^ (-((d : ℝ) / 2))) * (|Kk| * ‖ω‖ ^ (-γ k)) :=
          mul_le_mul p1 p2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hint : IntegrableOn (fun ω : Freq d => |Kj| * |Kk| * ‖ω‖ ^ (-a)) (closedBall 0 R) :=
    (integrableOn_rpow_neg_norm hd ha R).const_mul _
  have hI := norm_integral_le_of_norm_le (hint.mono_set whCell_subset_closedBall) hpt
  have hmono : ∫ ω in whCell (d := d) (D.h N), |Kj| * |Kk| * ‖ω‖ ^ (-a) ≤
      ∫ ω in closedBall (0 : Freq d) R, |Kj| * |Kk| * ‖ω‖ ^ (-a) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun x hx => whCell_subset_closedBall hx)
    filter_upwards with ω
    positivity
  have hball : ∫ ω in closedBall (0 : Freq d) R, |Kj| * |Kk| * ‖ω‖ ^ (-a) =
      |Kj| * |Kk| * (R ^ ((d : ℝ) - a) * I1) := by
    rw [integral_const_mul, setIntegral_rpow_neg_norm_closedBall hR]
  have hRpow : R ^ ((d : ℝ) - a) = (√d * π) ^ ((d : ℝ) - a) * Real.sqrt (D.h N ^ (2 * γ k - d)) := by
    have hsq : Real.sqrt (D.h N ^ (2 * γ k - d)) = D.h N ^ (-((d : ℝ) - a)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
      congr 1; simp only [a]; ring
    rw [hsq, Real.rpow_neg hh.le]
    simp only [R]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.2 hh.le), Real.inv_rpow hh.le]
  have hI1 : 0 ≤ I1 := setIntegral_nonneg measurableSet_closedBall fun u _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [whMat, abs_mul]
  rw [Real.norm_eq_abs] at hI
  calc |V / (2 * (2 * π) ^ d)| * |∫ ω in whCell (D.h N), whSym D f j N ω * whSym D f k N ω|
      ≤ |V / (2 * (2 * π) ^ d)| * (|Kj| * |Kk| * (R ^ ((d : ℝ) - a) * I1)) :=
        mul_le_mul_of_nonneg_left (hI.trans (hmono.trans hball.le)) (abs_nonneg _)
    _ = A * Real.sqrt (D.h N ^ (2 * γ k - d)) := by rw [hRpow]; simp only [A]; ring

/-- The growth part of `ass:C` for the Whittle matrix: `Ĩ_{h,kk} ≥ c h^{2γ_k-d}` (`γ_k < d/2`) or
`≥ c log(1/h)` (`γ_k = d/2`). -/
def WhGrowth (D : GridDesign d J) (f : Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (V : ℝ) : Prop :=
  ∀ k, ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ k < d / 2 then D.h N ^ (2 * γ k - d) else Real.log (1 / D.h N)) ≤ whMat D f V N k k

lemma whGrowth_pos (M : GridModelPaper D f μ e β γ γR) {V : ℝ} (hG : WhGrowth D f γ V) :
    ∀ᶠ N in atTop, ∀ k, 0 < whMat D f V N k k := by
  have hlog : ∀ᶠ N in atTop, 0 < Real.log (1 / D.h N) := by
    filter_upwards [M.design.h_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
    exact Real.log_pos (by rw [lt_div_iff₀ (M.design.h_pos N)]; linarith)
  rw [eventually_all]
  intro k
  obtain ⟨c, hc, hev⟩ := hG k
  filter_upwards [hev, hlog] with N h1 h2
  refine lt_of_lt_of_le ?_ h1
  have hh := M.design.h_pos N
  split_ifs
  · exact mul_pos hc (Real.rpow_pos_of_pos hh _)
  · exact mul_pos hc h2

/-- **Decoupling, `Γ_{kJ} = 0`** for `k ≠ J` (`supp/part3.tex:974-975`). -/
theorem whMat_gamma_col (M : GridModelPaper D f μ e β γ γR) {V : ℝ} (hG : WhGrowth D f γ V)
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (hΓ : Tendsto (fun N => normalize (whMat D f V N)) atTop (𝓝 Γ))
    {j : Fin (J + 1)} (hj : γ j = d / 2) (k : Fin (J + 1)) (hkj : k ≠ j) : Γ k j = 0 := by
  have hk : γ k < d / 2 := by
    rcases lt_or_gt_of_ne hkj with h | h
    · rw [← hj]; exact M.gamma_mono h
    · have := M.gamma_mono h; have := M.gamma_le k; linarith
  obtain ⟨C, hC⟩ := whMat_cross_le M V hj hk
  obtain ⟨cj, hcj, hevj⟩ := hG j
  obtain ⟨ck, hck, hevk⟩ := hG k
  have hjn : ¬ γ j < d / 2 := by rw [hj]; exact lt_irrefl _
  simp only [hjn, hk, ite_false, ite_true] at hevj hevk
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / D.h N) atTop atTop := by
      simp only [one_div]
      exact tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨M.design.h_tendsto, Eventually.of_forall M.design.h_pos⟩)
    exact Real.tendsto_log_atTop.comp this
  have hjev : ∀ᶠ N in atTop, min cj ck * Real.log (1 / D.h N) ≤ whMat D f V N j j := by
    filter_upwards [hevj, M.design.h_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N h hN
    have hl : 0 ≤ Real.log (1 / D.h N) :=
      Real.log_nonneg (by rw [le_div_iff₀ (M.design.h_pos N)]; linarith)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hl).trans h
  have hkev : ∀ᶠ N in atTop, min cj ck * D.h N ^ (2 * γ k - d) ≤ whMat D f V N k k :=
    hevk.mono fun N h => (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_pos_of_pos (M.design.h_pos N) _).le).trans h
  have hdec := GaussianLean.Skeleton.P3_decouple (x := fun N => Real.log (1 / D.h N))
    (y := fun N => D.h N ^ (2 * γ k - d)) (Jab := fun N => whMat D f V N j k)
    (Jaa := fun N => whMat D f V N j j) (Jbb := fun N => whMat D f V N k k) (c := min cj ck) (C := C)
    (lt_min hcj hck) hlog (fun N => Real.rpow_pos_of_pos (M.design.h_pos N) _)
    hC hjev hkev
  have h1 : Tendsto (fun N => normalize (whMat D f V N) k j) atTop (𝓝 (Γ k j)) :=
    (hΓ.apply_nhds k).apply_nhds j
  refine tendsto_nhds_unique h1 (hdec.congr' ?_)
  filter_upwards [whGrowth_pos M hG] with N hN
  rw [DecoupledInverse.normalize_apply, whMat_comm V N k j, Real.sqrt_mul (hN j).le]
  field_simp

end MLEJets.ClosedformA2W

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Decoupling of the boundary coordinate**: under `ass:C` (`WhGrowth`, `Δ_hĨ_hΔ_h → Γ` positive definite),
`(Ĩ_h⁻¹)_{JJ} · Ĩ_{h,JJ} → 1` for `γ_J = d/2`. -/
theorem whMat_inv_mul_tendsto (M : GridModelPaper D f μ e β γ γR) {V : ℝ} (hG : WhGrowth D f γ V)
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (hΓ : Tendsto (fun N => normalize (whMat D f V N)) atTop (𝓝 Γ))
    (hΓpd : Γ.PosDef) {j : Fin (J + 1)} (hj : γ j = d / 2) :
    Tendsto (fun N => (whMat D f V N)⁻¹ j j * whInfo D f V j N) atTop (𝓝 1) := by
  have h := tendsto_inv_apply_mul_of_decoupled (whGrowth_pos M hG) hΓ hΓpd.det_pos.ne' j
    (fun b hb => whMat_gamma_col M hG hΓ hj b hb)
  refine h.congr fun N => ?_
  rw [whMat_self]

/-- **`cor:closedform` (a2) with the bound `(Ĩ_h⁻¹)_{JJ}`** (the other coordinates estimated): for any
`GridModelPaper` satisfying `ass:C` for its Whittle information, and boundary coordinate `j`,
`(Ĩ_h⁻¹)_{jj}/var_N → eff_tap`, `eff_tap ≤ 1`, `< 1` for a non-flat taper. -/
theorem closedform_a2_general_whittle_inv (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1))
    (hj : γ j = d / 2) {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef) :
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) := by
  obtain ⟨H1, H2, H3⟩ := closedform_a2_general_whittle M j hj hχD hχ0 hD hDf
  refine ⟨?_, H2, H3⟩
  have h := (whMat_inv_mul_tendsto M hG hΓ hΓpd hj).mul H1
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [whGrowth_pos M hG] with N hN
  have hw : whInfo D f (volume.real Dd) j N ≠ 0 := by rw [← whMat_self]; exact (hN j).ne'
  field_simp

end MLEJets.ClosedformA2W
