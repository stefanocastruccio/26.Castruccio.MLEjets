import MLEJets.GridTaper.Companion5bSharpB
/-!
# Companion Theorem 5(b), HSs: the sharp pilot-score increment `(Δμ)`

(supplement `app:unknownbeta`, Proposition `onestep`, step (b), sharp form.)

* `deriv_alg_log`: `deriv_alg` with one logarithm (the derivative is linear in `ρ_i = ∂B_i/B_0`);
* `ratio_log`: `|∂B_i/B_0| ≤ C X^{-γ_i}X^{4|x-β|}(1+log X)`, `|B_i/B_0| ≤ C X^{-γ_i}X^{4|x-β|}` near `β`;
* `scoreMu_diff_le_log`: the pathwise mean value bound with the log-precise envelope;
* `det_sum_le`: `D_{jj}^{-1/2}∑_{𝒦_N}X^{-γ_j} ≤ C N^{d/2}`;
* **`scoreMuDiff_sharp`**: `|ŝ_μ(β̃)_j - ŝ_μ(β)_j| ≤ |β̃-β|·W_N` on `|β̃-β| ≤ |r_N|`, `W_N = O_P(N^{d/2}(1+log N))`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **`deriv_alg` with one logarithm**: if `|ρ_i| ≤ CLe_i`, `|q_i| ≤ Ce_i` (`L ≥ 1`, `0 ≤ e_i ≤ 1`), the
derivative `(-Zρ_0 - ∑_i(ρ_i - q_iρ_0)μ_i)q_j + (Z - ∑_i q_iμ_i)(ρ_j - q_jρ_0)` (linear in `ρ`) is
`≤ A(IT+1)Le_j`. -/
lemma deriv_alg_log {n : ℕ} {Z IT C L : ℝ} (ρ q μ e : Fin n → ℝ) (i0 j : Fin n) (hZ : |Z| ≤ IT) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1) (hρ : ∀ i, |ρ i| ≤ C * L * e i)
    (hq : ∀ i, |q i| ≤ C * e i) :
    |(-(Z * ρ i0) - ∑ i, (ρ i - q i * ρ i0) * μ i) * q j + (Z - ∑ i, q i * μ i) * (ρ j - q j * ρ i0)| ≤
      (C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)) * (IT + 1) * (L * e j) := by
  have hL0 : 0 < L := by linarith
  have h := deriv_alg (fun i => ρ i / L) q μ e i0 j hZ hC le_rfl he0 he1
    (fun i => by
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      calc |ρ i| ≤ C * L * e i := hρ i
        _ = C * 1 * e i * L := by ring)
    (fun i => (hq i).trans_eq (by ring))
  have e1 : (-(Z * ρ i0) - ∑ i, (ρ i - q i * ρ i0) * μ i) * q j + (Z - ∑ i, q i * μ i) * (ρ j - q j * ρ i0) =
      L * ((-(Z * (ρ i0 / L)) - ∑ i, (ρ i / L - q i * (ρ i0 / L)) * μ i) * q j +
        (Z - ∑ i, q i * μ i) * (ρ j / L - q j * (ρ i0 / L))) := by
    have : ∑ i, (ρ i - q i * ρ i0) * μ i = L * ∑ i, (ρ i / L - q i * (ρ i0 / L)) * μ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
    rw [this]; field_simp
  rw [e1, abs_mul, abs_of_pos hL0]
  calc L * |_| ≤ L * ((C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)) * (IT + 1) * (1 ^ 3 * e j)) :=
        mul_le_mul_of_nonneg_left h hL0.le
    _ = _ := by ring

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Log-precise pathwise mean value bound for the pilot-score increment**: with
`|∂B_i/B_0| ≤ C X^{-γ_i}(1+log X)`, `|B_i/B_0| ≤ C X^{-γ_i}`, `B_0 ≥ cX^{-t}` on `[β-ρ, β+ρ]`,
`|ŝ_μ(b)_j - ŝ_μ(β)_j| ≤ |b-β|·D_{jj}^{-1/2}∑_k A(I_kX^t/c + 1)(1+log X)X^{-γ_j}`. -/
theorem scoreMu_diff_le_log (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {C c ρ t : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (N : ℕ) (y : Fin (D.n N) → ℝ)
    (hmem : ∀ x ∈ Icc (β - ρ) (β + ρ), x ∈ Ioo lo hi ∧ (d : ℝ) < 2 * x)
    (hbd : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), ∀ i,
      |dBh D bβ N x i k / Bh D bβ N x 0 k| ≤
        C * (1 + Real.log (1 + ‖freqPt D.L k‖)) * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) ∧
      |Bh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i)))
    (hlow : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ), c * (1 + ‖freqPt D.L k‖) ^ (-t) ≤ Bh D bβ N x 0 k)
    {b : ℝ} (hb : |b - β| ≤ ρ) (j : Fin (J + 1)) :
    |scoreMu D bβ μ β N b y j - scoreMu D bβ μ β N β y j| ≤
      |b - β| * ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹ *
        ∑ k ∈ D.K N, (C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)) *
          (Complex.normSq (coefVal (D.w N k) y) * ((1 + ‖freqPt D.L k‖) ^ t / c) + 1) *
          ((1 + Real.log (1 + ‖freqPt D.L k‖)) * (1 + ‖freqPt D.L k‖) ^ (-(γ j)))) := by
  set Aμ := C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)
  set s := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹
  have hs : 0 ≤ s := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [scoreMu_apply, scoreMu_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hs,
    mul_left_comm (|b - β|) s]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  set I := Complex.normSq (coefVal (D.w N k) y)
  have hI : 0 ≤ I := Complex.normSq_nonneg _
  set X := 1 + ‖freqPt D.L k‖
  have hX1 : 1 ≤ X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  have hX0 : 0 < X := by linarith
  set F : ℝ → ℝ := fun x => (I / Bh D bβ N x 0 k - ∑ i, Bh D bβ N x i k / Bh D bβ N x 0 k * μ i) *
    (Bh D bβ N x j k / Bh D bβ N x 0 k)
  set F' : ℝ → ℝ := fun x =>
    (-(I / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) -
      ∑ i, (dBh D bβ N x i k / Bh D bβ N x 0 k -
        Bh D bβ N x i k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) * μ i) *
      (Bh D bβ N x j k / Bh D bβ N x 0 k) +
    (I / Bh D bβ N x 0 k - ∑ i, Bh D bβ N x i k / Bh D bβ N x 0 k * μ i) *
      (dBh D bβ N x j k / Bh D bβ N x 0 k -
        Bh D bβ N x j k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k))
  have hder : ∀ x ∈ Icc (β - ρ) (β + ρ), HasDerivAt F (F' x) x := by
    intro x hx
    obtain ⟨hxI, hxd⟩ := hmem x hx
    have hB := fun i => A.hasDerivAt_Bh hγ hxI hxd i D N k
    have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le (by positivity) (hlow k hk x hx)
    have hne := hpos.ne'
    have hq : ∀ i, HasDerivAt (fun x => Bh D bβ N x i k / Bh D bβ N x 0 k)
        (dBh D bβ N x i k / Bh D bβ N x 0 k -
          Bh D bβ N x i k / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k)) x := fun i => by
      have := (hB i).div (hB 0) hne
      convert this using 1
      field_simp
    have hz : HasDerivAt (fun x => I / Bh D bβ N x 0 k)
        (-(I / Bh D bβ N x 0 k * (dBh D bβ N x 0 k / Bh D bβ N x 0 k))) x := by
      have := (hasDerivAt_const x I).div (hB 0) hne
      convert this using 1
      field_simp
      ring
    have h := (hz.sub (HasDerivAt.sum (u := Finset.univ) fun i _ => (hq i).mul_const (μ i))).mul (hq j)
    convert h using 1
    · funext z; simp only [F, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply]
    · simp only [F', Pi.sub_apply, Finset.sum_apply]
  have hbound : ∀ x ∈ Icc (β - ρ) (β + ρ), |F' x| ≤
      Aμ * (I * (X ^ t / c) + 1) * ((1 + Real.log X) * X ^ (-(γ j))) := by
    intro x hx
    have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le (by positivity) (hlow k hk x hx)
    have hZ : |I / Bh D bβ N x 0 k| ≤ I * (X ^ t / c) := by
      rw [abs_of_nonneg (div_nonneg hI hpos.le), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hI
      rw [inv_le_comm₀ hpos (by positivity), inv_div]
      have := hlow k hk x hx
      rwa [Real.rpow_neg hX0.le, ← div_eq_mul_inv] at this
    have hL1 : 1 ≤ 1 + Real.log X := by have := Real.log_nonneg hX1; linarith
    exact deriv_alg_log (fun i => dBh D bβ N x i k / Bh D bβ N x 0 k) (fun i => Bh D bβ N x i k / Bh D bβ N x 0 k)
      μ (fun i => X ^ (-(γ i))) 0 j hZ hC hL1 (fun i => by positivity)
      (fun i => Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith [hγ i]))
      (fun i => (hbd k hk x hx i).1.trans_eq (by ring)) (fun i => (hbd k hk x hx i).2)
  have hβmem : β ∈ Icc (β - ρ) (β + ρ) := by
    have := (abs_nonneg _).trans hb; exact ⟨by linarith, by linarith⟩
  have hbmem : b ∈ Icc (β - ρ) (β + ρ) := by
    rcases abs_le.1 hb with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hmvt := (convex_Icc (β - ρ) (β + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (C := Aμ * (I * (X ^ t / c) + 1) * ((1 + Real.log X) * X ^ (-(γ j))))
    (fun x hx => (hder x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbound x hx) hβmem hbmem
  simp only [Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (mul_comm _ _)

/-- `X^{-(2β+γ)}·(X^{2a}M)/(cX^{-2β}X^{-2a}) = (1/c)·X^{-γ}·(X^{4a}M)`. -/
lemma rpow_ratio_eq {X c b g a M : ℝ} (hX : 0 < X) (hc : 0 < c) :
    X ^ (-(2 * b + g)) * (X ^ (2 * a) * M) / (c * X ^ (-(2 * b)) * X ^ (-(2 * a))) =
      1 / c * X ^ (-g) * (X ^ (4 * a) * M) := by
  have e1 : X ^ (-(2 * b + g)) = X ^ (-(2 * b)) * X ^ (-g) := by rw [← Real.rpow_add hX]; ring_nf
  have e2 : X ^ (4 * a) = X ^ (2 * a) * X ^ (2 * a) := by rw [← Real.rpow_add hX]; ring_nf
  have e3 : X ^ (-(2 * a)) = (X ^ (2 * a))⁻¹ := Real.rpow_neg hX.le _
  have h1 : 0 < X ^ (-(2 * b)) := Real.rpow_pos_of_pos hX _
  have h2 : 0 < X ^ (2 * a) := Real.rpow_pos_of_pos hX _
  rw [e1, e2, e3]; field_simp

/-- **Log-precise ratio bounds** near `β`: `|∂_βB_j/B_0|(k;x) ≤ C X^{-γ_j}·X^{4|x-β|}(1+log X)` and
`|B_j/B_0|(k;x) ≤ C X^{-γ_j}·X^{4|x-β|}`, `|x-β| ≤ ρ₀`, `k ∈ 𝒦_N`. -/
theorem ratio_log (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : 0 < ε) (hlo : lo < β - ρ₀)
    (hhi : β + ρ₀ < hi) (hd : (d : ℝ) < 2 * (β - ρ₀) - 2 * ε) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∃ h₁ > 0, ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ₀) (β + ρ₀),
      |dBh D bβ N x j k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ j)) *
        ((1 + ‖freqPt D.L k‖) ^ (4 * |x - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖))) ∧
      |Bh D bβ N x j k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ j)) *
        (1 + ‖freqPt D.L k‖) ^ (4 * |x - β|) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hdρ : (d : ℝ) < 2 * (β - ρ₀) := by linarith
  obtain ⟨Cj, hCj0, hCj⟩ := gridB_iter_upper_log Mo A hρ₀ hε hlo hhi hd j
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_log Mo A hρ₀ hlo hhi hdρ
  refine ⟨Cj * (1 / c), by positivity, min h₀ (min 1 ((2 - D.c) * π)), ?_, ?_⟩
  · have hc1 : D.c < 1 := Mo.design.c_lt_one
    have : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
    exact lt_min hh₀ (lt_min one_pos this)
  intro N hN k hk x hx
  have hNa : D.h N ≤ h₀ := hN.trans (min_le_left _ _)
  have hNb : D.h N ≤ min 1 ((2 - D.c) * π) := hN.trans (min_le_right _ _)
  have hxI : x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd2x : (d : ℝ) < 2 * x := by linarith [hx.1]
  set X := 1 + ‖freqPt D.L k‖
  have hX0 : 0 < X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  set Lw := c * X ^ (-(2 * β)) * X ^ (-(2 * |x - β|))
  have hLw : 0 < Lw := by positivity
  have hB0 : Lw ≤ Bh D bβ N x 0 k := hlow N hNa x hx k
  have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le hLw hB0
  have hint : Integrable (bβ x j) := by
    obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hxI hd2x 0 (by norm_num) j
    exact hbi.mono' ((A.assC x hxI).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω x (mem_ball_self hε))
  have hdB : |dBh D bβ N x j k| ≤ Cj * X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 1) := by
    rw [A.dBh_eq hγ hxI hd2x j hint D N k]
    have := hCj N hNb x hx 1 (by norm_num) k hk
    simpa [iteratedDeriv_one] using this
  have hB : |Bh D bβ N x j k| ≤ Cj * X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 0) := by
    have := hCj N hNb x hx 0 (by norm_num) k hk
    simp only [iteratedDeriv_zero] at this
    exact this
  have hlog0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg (show 1 ≤ X by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]); linarith
  rw [abs_div, abs_div, abs_of_pos hpos]
  constructor
  · calc |dBh D bβ N x j k| / Bh D bβ N x 0 k
        ≤ Cj * X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 1) / Lw :=
          div_le_div₀ (by positivity) hdB hLw hB0
      _ = Cj * (X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 1) /
            (c * X ^ (-(2 * β)) * X ^ (-(2 * |x - β|)))) := by simp only [Lw]; ring
      _ = _ := by rw [rpow_ratio_eq hX0 hc]; simp only [X]; ring_nf
  · calc |Bh D bβ N x j k| / Bh D bβ N x 0 k
        ≤ Cj * X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 0) / Lw :=
          div_le_div₀ (by positivity) hB hLw hB0
      _ = Cj * (X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ 0) /
            (c * X ^ (-(2 * β)) * X ^ (-(2 * |x - β|)))) := by simp only [Lw]; ring
      _ = _ := by rw [rpow_ratio_eq hX0 hc]; simp only [X]; ring_nf

/-- **Envelope sum**: `D_{jj}^{-1/2}∑_{𝒦_N}(1+|k|)^{-γ_j} ≤ C(cπ/h)^{d/2}` eventually (Cauchy–Schwarz,
`env_sq_sum_le` at `κ = 0`, `#𝒦_N ≲ N^d`). -/
theorem det_sum_le (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (j : Fin (J + 1)) :
    ∃ C, ∀ᶠ N in atTop, (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹ *
      ∑ k ∈ D.K N, (1 + ‖freqPt D.L k‖) ^ (-(γ j)) ≤ C * Nh D N ^ ((d : ℝ) / 2) := by
  have hL := Mo.design.L_pos
  obtain ⟨B, hB⟩ := env_sq_sum_le (μ := μ) R Mo A le_rfl j
  set m := D.L / π + 1
  have hm : 0 ≤ m := add_nonneg (div_nonneg hL.le Real.pi_pos.le) zero_le_one
  set C₀ := |B| * m ^ d * 2 ^ (d : ℝ)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨Real.sqrt C₀, ?_⟩
  filter_upwards [hB, (aE_diag_tendsto R Mo A j.castSucc).eventually_gt_atTop 0,
    (Nh_tendsto Mo).eventually_ge_atTop 1] with N hBN hDN hRN
  set Rn := D.c * π / D.h N
  have hRe : Nh D N = Rn := rfl
  rw [hRe] at hRN ⊢
  have hR0 : 0 ≤ Rn := by linarith
  set Dj := gramDiag (D.K N) (aE D bβ N μ β) j.castSucc
  set S := ∑ k ∈ D.K N, (1 + ‖freqPt D.L k‖) ^ (-(γ j))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hL0 : 0 ≤ (Real.sqrt Dj)⁻¹ * S := by positivity
  have hcard : ((D.K N).card : ℝ) ≤ m ^ d * (1 + Rn) ^ (d : ℝ) := by
    have h := GaussianLean.TaperGrid.card_lat_le_of_norm_le hL hR0 (T := D.K N) fun k hk => Mo.norm_freq_le hk
    refine h.trans ?_
    rw [Real.rpow_natCast, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    show Rn * D.L / π + 1 ≤ (D.L / π + 1) * (1 + Rn)
    have : Rn * D.L / π = D.L / π * Rn := by ring
    rw [this]; nlinarith [div_nonneg hL.le Real.pi_pos.le]
  have hCS : S ^ 2 ≤ (D.K N).card * ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-(γ j) + 0)) ^ 2 := by
    simp only [add_zero]; exact sq_sum_le_card_mul_sum_sq
  have hBN' : ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-(γ j) + 0)) ^ 2 ≤ |B| * Dj := by
    refine hBN.trans ?_
    simp only [mul_zero, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self B) hDN.le
  have h2 : (1 + Rn) ^ (d : ℝ) ≤ 2 ^ (d : ℝ) * (Rn ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (Rn ^ ((d : ℝ) / 2)), ← Real.rpow_mul hR0]
    have : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = d := by push_cast; ring
    rw [this, ← Real.mul_rpow (by norm_num) hR0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg d)
  have hsq : ((Real.sqrt Dj)⁻¹ * S) ^ 2 ≤ C₀ * (Rn ^ ((d : ℝ) / 2)) ^ 2 := by
    have e1 : ((Real.sqrt Dj)⁻¹ * S) ^ 2 = S ^ 2 / Dj := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hDN.le]; ring
    rw [e1, div_le_iff₀ hDN]
    calc S ^ 2 ≤ (D.K N).card * (|B| * Dj) := hCS.trans (mul_le_mul_of_nonneg_left hBN' (by positivity))
      _ ≤ m ^ d * (2 ^ (d : ℝ) * (Rn ^ ((d : ℝ) / 2)) ^ 2) * (|B| * Dj) := by
          gcongr; exact hcard.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C₀ * (Rn ^ ((d : ℝ) / 2)) ^ 2 * Dj := by simp only [C₀]; ring
  have hRa : 0 ≤ Rn ^ ((d : ℝ) / 2) := Real.rpow_nonneg hR0 _
  calc (Real.sqrt Dj)⁻¹ * S = Real.sqrt (((Real.sqrt Dj)⁻¹ * S) ^ 2) := (Real.sqrt_sq hL0).symm
    _ ≤ Real.sqrt (C₀ * (Rn ^ ((d : ℝ) / 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C₀ * Rn ^ ((d : ℝ) / 2) := by rw [Real.sqrt_mul hC₀, Real.sqrt_sq hRa]

/-- **Sharp `(Δμ)`** (paper step (b), sharp form): there is a nonnegative `W_N = O_P(N^{d/2}(1+log(1+N)))`
(`N = cπ/h`) such that eventually, pathwise, `‖ŝ_μ(b) - ŝ_μ(β)‖ ≤ |b-β|·W_N` for every `|b-β| ≤ |r_N|`. -/
theorem scoreMuDiff_sharp (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    ∃ W : (N : ℕ) → Ω N → ℝ, (∀ N ω, 0 ≤ W N ω) ∧
      IsBigOP P atTop W (fun N => Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N))) ∧
      ∀ᶠ N in atTop, ∀ ω, ∀ b : ℝ, |b - β| ≤ |pilotRateH D N| →
        ‖scoreMu D bβ μ β N b (ξ N ω).ofLp - scoreMu D bβ μ β N β (ξ N ω).ofLp‖ ≤ |b - β| * W N ω := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  set m := min (min (β - lo) (hi - β)) ((2 * β - d) / 2)
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)) (by linarith)
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := min_le_right _ _
  set ρ := m / 8
  have hρ : 0 < ρ := by positivity
  have hlo' : lo < β - ρ := by simp only [ρ]; linarith
  have hhi' : β + ρ < hi := by simp only [ρ]; linarith
  have hd : (d : ℝ) < 2 * (β - ρ) - 2 * ρ := by simp only [ρ]; linarith
  have hdρ : (d : ℝ) < 2 * (β - ρ) := by linarith
  choose C1 hC1 h1 hh1 hb1 using fun i => ratio_log Mo A hρ.le hρ hlo' hhi' hd i
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_log Mo A hρ.le hlo' hhi' hdρ
  obtain ⟨Cp, hCp0, hCp⟩ := integral_pgram_le Mo ξ hξ
  choose Cd hCd using fun j => det_sum_le (μ := μ) R Mo A j
  set C := 4 * ∑ i, C1 i
  have hC : 0 ≤ C := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC1 i; positivity
  have hCi : ∀ i, 4 * C1 i ≤ C := fun i => by
    have := Finset.single_le_sum (f := C1) (fun i _ => hC1 i) (Finset.mem_univ i)
    simp only [C]; linarith
  set Aμ := C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)
  have hAμ : 0 ≤ Aμ := by positivity
  set c' := c / 2
  have hc' : 0 < c' := by positivity
  set r := pilotRateH D
  set Xk : (Fin d → ℤ) → ℝ := fun k => 1 + ‖freqPt D.L k‖
  have hX1 : ∀ k, 1 ≤ Xk k := fun k => by simp only [Xk]; linarith [norm_nonneg (freqPt D.L k)]
  have hLk : ∀ k, 1 ≤ 1 + Real.log (Xk k) := fun k => by have := Real.log_nonneg (hX1 k); linarith
  set s : ℕ → Fin (J + 1) → ℝ := fun N j => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹
  have hs0 : ∀ N j, 0 ≤ s N j := fun N j => inv_nonneg.2 (Real.sqrt_nonneg _)
  set Ik : ∀ N, (Fin d → ℤ) → Ω N → ℝ := fun N k ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)
  set Q : Fin (J + 1) → (Fin d → ℤ) → ℝ := fun j k => (1 + Real.log (Xk k)) * Xk k ^ (-(γ j))
  set W : ∀ N, Ω N → ℝ := fun N ω => 1 * ∑ j, s N j * ∑ k ∈ D.K N,
    Aμ * (Ik N k ω * (Xk k ^ (2 * β) / c') + 1) * Q j k
  have hterm0 : ∀ N ω j k, 0 ≤ Aμ * (Ik N k ω * (Xk k ^ (2 * β) / c') + 1) * Q j k := fun N ω j k => by
    have := hX1 k
    have := hLk k
    have : 0 ≤ Ik N k ω := Complex.normSq_nonneg _
    have : 0 ≤ Xk k := by linarith
    simp only [Q]; positivity
  have hinner0 : ∀ N ω j, 0 ≤ s N j * ∑ k ∈ D.K N, Aμ * (Ik N k ω * (Xk k ^ (2 * β) / c') + 1) * Q j k :=
    fun N ω j => mul_nonneg (hs0 N j) (Finset.sum_nonneg fun k _ => hterm0 N ω j k)
  have hW0 : ∀ N ω, 0 ≤ W N ω := fun N ω => by
    simp only [W, one_mul]; exact Finset.sum_nonneg fun j _ => hinner0 N ω j
  have hIint : ∀ N k, Integrable (Ik N k) (P N) := fun N k =>
    (hξ N).integrable_comp ((memLp_normSq_coefVal (D.S f N) (D.w N k)).integrable one_le_two)
  have hsmall : ∀ᶠ N in atTop, |r N| ≤ ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact (this.eventually (gt_mem_nhds hρ)).mono fun _ h => h.le
  have hh : ∀ᶠ N in atTop, D.h N ≤ h₀ ∧ ∀ i, D.h N ≤ h1 i := by
    have ht := Mo.design.h_tendsto
    refine (ht.eventually (gt_mem_nhds hh₀)).and (eventually_all.2 fun i =>
      ht.eventually (gt_mem_nhds (hh1 i))) |>.mono ?_
    exact fun N h => ⟨h.1.le, fun i => (h.2 i).le⟩
  refine ⟨W, hW0, ?_, ?_⟩
  · -- Markov
    set Cf := Aμ * (Cp / c' + 1) * ∑ j, Cd j
    refine isBigOP_of_integral_le_mul' hW0 (fun N => (integral_lin_pgram (P := P N) Finset.univ (D.K N) (Ik N)
      (hIint N) 1 Aμ (s N) (fun k => Xk k ^ (2 * β) / c') Q).1)
      (Eventually.of_forall fun N => by
        have hN : 0 < Nh D N := div_pos (mul_pos Mo.design.c_pos Real.pi_pos) (Mo.design.h_pos N)
        have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith)
        have := Real.rpow_pos_of_pos hN ((d : ℝ) / 2)
        positivity) (C := Cf) ?_
    have hhp : ∀ᶠ N in atTop, D.h N ≤ min 1 ((2 - D.c) * π) := by
      have hc1 : D.c < 1 := Mo.design.c_lt_one
      have : 0 < min 1 ((2 - D.c) * π) := lt_min one_pos (mul_pos (by linarith) Real.pi_pos)
      exact (Mo.design.h_tendsto.eventually (gt_mem_nhds this)).mono fun _ h => h.le
    filter_upwards [hhp, eventually_all.2 hCd] with N hN hCdN
    rw [(integral_lin_pgram (P := P N) Finset.univ (D.K N) (Ik N) (hIint N) 1 Aμ (s N)
      (fun k => Xk k ^ (2 * β) / c') Q).2]
    set LY := 1 + Real.log (1 + Nh D N)
    have hpt : ∀ j, ∀ k ∈ D.K N, Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk k ^ (2 * β) / c') + 1) * Q j k ≤
        Aμ * (Cp / c' + 1) * LY * Xk k ^ (-(γ j)) := by
      intro j k hk
      have hX1' := hX1 k
      have hX0 : 0 < Xk k := by linarith
      have hEI : ∫ ω, Ik N k ω ∂(P N) ≤ Cp * Xk k ^ (-(2 * β)) := hCp N hN k hk
      have e1 : Xk k ^ (-(2 * β)) * Xk k ^ (2 * β) = 1 := by
        rw [← Real.rpow_add hX0]; simp
      have hA1 : (∫ ω, Ik N k ω ∂(P N)) * (Xk k ^ (2 * β) / c') + 1 ≤ Cp / c' + 1 := by
        calc (∫ ω, Ik N k ω ∂(P N)) * (Xk k ^ (2 * β) / c') + 1
            ≤ Cp * Xk k ^ (-(2 * β)) * (Xk k ^ (2 * β) / c') + 1 := by gcongr
          _ = Cp / c' + 1 := by
              rw [show Cp * Xk k ^ (-(2 * β)) * (Xk k ^ (2 * β) / c') =
                Cp * (Xk k ^ (-(2 * β)) * Xk k ^ (2 * β)) / c' by ring, e1, mul_one]
      have hXY : Xk k ≤ 1 + Nh D N := add_le_add_right (Mo.norm_freq_le hk) 1
      have hQ : Q j k ≤ LY * Xk k ^ (-(γ j)) := by
        simp only [Q, LY]
        gcongr
      have hEI0 : 0 ≤ ∫ ω, Ik N k ω ∂(P N) := integral_nonneg fun ω => Complex.normSq_nonneg _
      have hQ0 : 0 ≤ Q j k := by have := hLk k; simp only [Q]; positivity
      calc Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk k ^ (2 * β) / c') + 1) * Q j k
          ≤ Aμ * (Cp / c' + 1) * (LY * Xk k ^ (-(γ j))) := by gcongr
        _ = _ := by ring
    have hK : 0 ≤ Aμ * (Cp / c' + 1) * LY := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by
        have : 0 < Nh D N := div_pos (mul_pos Mo.design.c_pos Real.pi_pos) (Mo.design.h_pos N)
        linarith)
      positivity
    calc 1 * ∑ j, s N j * ∑ k ∈ D.K N, Aμ * ((∫ ω, Ik N k ω ∂(P N)) * (Xk k ^ (2 * β) / c') + 1) * Q j k
        ≤ 1 * ∑ j, s N j * ∑ k ∈ D.K N, Aμ * (Cp / c' + 1) * LY * Xk k ^ (-(γ j)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hpt j k hk) (hs0 N j)) zero_le_one
      _ = Aμ * (Cp / c' + 1) * LY * ∑ j, (s N j * ∑ k ∈ D.K N, Xk k ^ (-(γ j))) := by
          rw [one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ Aμ * (Cp / c' + 1) * LY * ∑ j, Cd j * Nh D N ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hCdN j) hK
      _ = Cf * (Nh D N ^ ((d : ℝ) / 2) * LY) := by simp only [Cf]; rw [← Finset.sum_mul]; ring
  · -- pathwise domination
    filter_upwards [hsmall, hh, rpow_pilot_le_two Mo] with N hrN hhN h2N ω b hb
    have hρN : 0 ≤ |r N| := abs_nonneg _
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (hW0 N ω))).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hmem : ∀ x ∈ Icc (β - |r N|) (β + |r N|), x ∈ Ioo lo hi ∧ (d : ℝ) < 2 * x := fun x hx =>
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1]⟩
    have hIcc : ∀ x ∈ Icc (β - |r N|) (β + |r N|), x ∈ Icc (β - ρ) (β + ρ) ∧ |x - β| ≤ |r N| := fun x hx =>
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    have h4 : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - |r N|) (β + |r N|), Xk k ^ (4 * |x - β|) ≤ 4 := by
      intro k hk x hx
      have h2 := h2N |x - β| (abs_nonneg _) (hIcc x hx).2 k hk
      have e : Xk k ^ (4 * |x - β|) = (Xk k ^ (2 * |x - β|)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hX1 k])]; push_cast; ring_nf
      rw [e]
      have : 0 ≤ Xk k ^ (2 * |x - β|) := by have := hX1 k; positivity
      nlinarith
    have hbd : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - |r N|) (β + |r N|), ∀ i,
        |dBh D bβ N x i k / Bh D bβ N x 0 k| ≤
          C * (1 + Real.log (1 + ‖freqPt D.L k‖)) * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) ∧
        |Bh D bβ N x i k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ i)) := by
      intro k hk x hx i
      obtain ⟨hx', -⟩ := hIcc x hx
      obtain ⟨hA, hB⟩ := hb1 i N (hhN.2 i) k hk x hx'
      have h4' := h4 k hk x hx
      have hXg : 0 ≤ Xk k ^ (-(γ i)) := by have := hX1 k; positivity
      have hL := hLk k
      have hC1i := hC1 i
      have hCi' := hCi i
      constructor
      · refine hA.trans ?_
        calc C1 i * Xk k ^ (-(γ i)) * (Xk k ^ (4 * |x - β|) * (1 + Real.log (Xk k)))
            ≤ C1 i * Xk k ^ (-(γ i)) * (4 * (1 + Real.log (Xk k))) := by gcongr
          _ = 4 * C1 i * (1 + Real.log (Xk k)) * Xk k ^ (-(γ i)) := by ring
          _ ≤ _ := by gcongr
      · refine hB.trans ?_
        calc C1 i * Xk k ^ (-(γ i)) * Xk k ^ (4 * |x - β|) ≤ C1 i * Xk k ^ (-(γ i)) * 4 := by gcongr
          _ = 4 * C1 i * Xk k ^ (-(γ i)) := by ring
          _ ≤ _ := by gcongr
    have hlow' : ∀ k ∈ D.K N, ∀ x ∈ Icc (β - |r N|) (β + |r N|),
        c' * (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) ≤ Bh D bβ N x 0 k := by
      intro k hk x hx
      obtain ⟨hx', hxr⟩ := hIcc x hx
      refine le_trans ?_ (hlow N hhN.1 x hx' k)
      have h2 := h2N |x - β| (abs_nonneg _) hxr k hk
      have hX0 : 0 < Xk k := by linarith [hX1 k]
      have hpos : 0 < Xk k ^ (2 * |x - β|) := Real.rpow_pos_of_pos hX0 _
      have e : Xk k ^ (-(2 * |x - β|)) = (Xk k ^ (2 * |x - β|))⁻¹ := Real.rpow_neg hX0.le _
      have hinv : (1 : ℝ) / 2 ≤ Xk k ^ (-(2 * |x - β|)) := by
        rw [e, one_div]; exact inv_anti₀ hpos h2
      have hP : 0 ≤ Xk k ^ (-(2 * β)) := Real.rpow_nonneg hX0.le _
      calc c' * Xk k ^ (-(2 * β)) = c * Xk k ^ (-(2 * β)) * (1 / 2) := by simp only [c']; ring
        _ ≤ c * Xk k ^ (-(2 * β)) * Xk k ^ (-(2 * |x - β|)) := by gcongr
    have hbr : |b - β| ≤ |r N| := hb
    have h := scoreMu_diff_le_log (μ := μ) A hγ hc' hC N (ξ N ω).ofLp hmem hbd hlow' hbr j
    refine h.trans ?_
    calc _ ≤ |b - β| * (s N j * ∑ k ∈ D.K N, Aμ * (Ik N k ω * (Xk k ^ (2 * β) / c') + 1) * Q j k) := le_rfl
      _ ≤ |b - β| * W N ω := mul_le_mul_of_nonneg_left (by
          simp only [W, one_mul]
          exact Finset.single_le_sum (f := fun j => s N j * ∑ k ∈ D.K N,
            Aμ * (Ik N k ω * (Xk k ^ (2 * β) / c') + 1) * Q j k) (fun j _ => hinner0 N ω j)
            (Finset.mem_univ j)) (abs_nonneg _)

end Microergodic.C5b
