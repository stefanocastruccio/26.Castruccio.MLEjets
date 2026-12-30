import MLEJets.GridTaper.Companion5bScoreMu
/-!
# Companion Theorem 5(b), step (b): deterministic bounds for the pilot-score increment `(Δμ)`

(supplement `app:unknownbeta`, Proposition `onestep`, step (b), "uniformity in `β'`".)

* `deriv_alg`: the algebraic bound on `∂_x[(Z - ∑_i q_iμ_i) q_j]` from bounds on the ratios
  `ρ_i = ∂B_i/B_0`, `q_i = B_i/B_0` and on `Z = I/B_0`;
* `Bh_ratio_le`: `|B^h_j/B^h_0|(k;x) ≤ C(1+|k|)^{-γ_j+4ρ+η}` uniformly near `β` (the `r = 0` analogue of
  `dBh_ratio_le`);
* `env_sq_sum_le`: `∑_{𝒦_N}((1+|k|)^{-γ_j+κ})² ≤ B(1+cπ/h)^{2κ}D_{jj}`;
* **`det_rate`**: `|r_N|·D_{jj}^{-1/2}∑_{𝒦_N}(1+|k|)^{-γ_j+κ} ≤ C N^{3d/8+κ}` eventually (Cauchy–Schwarz,
  `#𝒦_N ≲ N^d`, `r_N²N^{d/4} → 0`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **The algebraic derivative bound** for `(Z - ∑_i q_iμ_i)q_j`, whose derivative is
`(-Zρ_0 - ∑_i(ρ_i - q_iρ_0)μ_i)q_j + (Z - ∑_i q_iμ_i)(ρ_j - q_jρ_0)`. -/
lemma deriv_alg {n : ℕ} {Z IT C p : ℝ} (ρ q μ e : Fin n → ℝ) (i0 j : Fin n) (hZ : |Z| ≤ IT) (hC : 0 ≤ C)
    (hp : 1 ≤ p) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1) (hρ : ∀ i, |ρ i| ≤ C * p * e i)
    (hq : ∀ i, |q i| ≤ C * p * e i) :
    |(-(Z * ρ i0) - ∑ i, (ρ i - q i * ρ i0) * μ i) * q j + (Z - ∑ i, q i * μ i) * (ρ j - q j * ρ i0)| ≤
      (C ^ 2 + (C + C ^ 2) + 2 * (∑ i, |μ i|) * C * (C + C ^ 2)) * (IT + 1) * (p ^ 3 * e j) := by
  set M := ∑ i, |μ i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hIT : 0 ≤ IT := (abs_nonneg _).trans hZ
  have hp0 : 0 ≤ p := by linarith
  have hej := he0 j
  have h0 : |ρ i0| ≤ C * p := by
    have := hρ i0
    have : C * p * e i0 ≤ C * p := mul_le_of_le_one_right (by positivity) (he1 i0)
    linarith
  have hpp : p ≤ p ^ 2 := by nlinarith
  have hpp3 : p ^ 2 ≤ p ^ 3 := by nlinarith
  have hrq : ∀ i, |ρ i - q i * ρ i0| ≤ (C + C ^ 2) * p ^ 2 * e i := by
    intro i
    have h1 := hρ i
    have h2 : |q i * ρ i0| ≤ C * p * e i * (C * p) := by
      rw [abs_mul]; exact mul_le_mul (hq i) h0 (abs_nonneg _) (by have := he0 i; positivity)
    have h3 : C * p * e i ≤ C * p ^ 2 * e i := by
      have := he0 i
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp hC) this
    calc |ρ i - q i * ρ i0| ≤ |ρ i| + |q i * ρ i0| := abs_sub _ _
      _ ≤ C * p ^ 2 * e i + C * p * e i * (C * p) := by linarith
      _ = (C + C ^ 2) * p ^ 2 * e i := by ring
  have hS1 : |∑ i, (ρ i - q i * ρ i0) * μ i| ≤ M * ((C + C ^ 2) * p ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, mul_comm (|μ i|)]
    refine mul_le_mul_of_nonneg_right ((hrq i).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (he1 i)
  have hS2 : |∑ i, q i * μ i| ≤ M * (C * p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, mul_comm (|μ i|)]
    refine mul_le_mul_of_nonneg_right ((hq i).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (he1 i)
  have hA : |-(Z * ρ i0) - ∑ i, (ρ i - q i * ρ i0) * μ i| ≤ IT * (C * p) + M * ((C + C ^ 2) * p ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add ?_ hS1)
    rw [abs_neg, abs_mul]; exact mul_le_mul hZ h0 (abs_nonneg _) hIT
  have hB : |Z - ∑ i, q i * μ i| ≤ IT + M * (C * p) := (abs_sub _ _).trans (add_le_add hZ hS2)
  have hqj := hq j
  have hrj := hrq j
  calc _ ≤ |-(Z * ρ i0) - ∑ i, (ρ i - q i * ρ i0) * μ i| * |q j| +
        |Z - ∑ i, q i * μ i| * |ρ j - q j * ρ i0| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (IT * (C * p) + M * ((C + C ^ 2) * p ^ 2)) * (C * p * e j) +
        (IT + M * (C * p)) * ((C + C ^ 2) * p ^ 2 * e j) :=
        add_le_add (mul_le_mul hA hqj (abs_nonneg _) (by positivity))
          (mul_le_mul hB hrj (abs_nonneg _) (by positivity))
    _ = IT * (C ^ 2 + (C + C ^ 2)) * (p ^ 2 * e j) + 2 * M * C * (C + C ^ 2) * (p ^ 3 * e j) := by ring
    _ ≤ IT * (C ^ 2 + (C + C ^ 2)) * (p ^ 3 * e j) + 2 * M * C * (C + C ^ 2) * (p ^ 3 * e j) := by
        gcongr
    _ ≤ _ := by
        have hpe : 0 ≤ p ^ 3 * e j := by positivity
        have hc1 : 0 ≤ C ^ 2 + (C + C ^ 2) := by positivity
        have hc2 : 0 ≤ 2 * M * C * (C + C ^ 2) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hc1 hpe) hIT, mul_nonneg hc2 hpe, mul_nonneg (mul_nonneg hc2 hpe) hIT,
          mul_nonneg hc1 hpe]

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Uniform bound for `B^h_j/B^h_0`** near `β`: `≤ C(1+|k|)^{-γ_j + 4ρ + η}`. -/
theorem Bh_ratio_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hlo : lo < β - ρ) (hhi : β + ρ < hi)
    (hη : 0 < η) (hd : (d : ℝ) < 2 * (β - ρ) - η) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∃ h₁ > 0, ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ),
      |Bh D bβ N x j k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ j) + (4 * ρ + η)) := by
  have hdρ : (d : ℝ) < 2 * (β - ρ) := by linarith
  obtain ⟨Cj, hCj0, hCj⟩ := gridB_iter_upper Mo A hlo hhi hη hd j
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_unif Mo A hρ hlo hhi hdρ
  refine ⟨Cj / c, by positivity, min h₀ (min 1 ((2 - D.c) * π)), ?_, ?_⟩
  · have hc1 : D.c < 1 := Mo.design.c_lt_one
    have : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
    exact lt_min hh₀ (lt_min one_pos this)
  intro N hN k hk x hx
  have hNa : D.h N ≤ h₀ := hN.trans (min_le_left _ _)
  have hNb : D.h N ≤ min 1 ((2 - D.c) * π) := hN.trans (min_le_right _ _)
  set X := 1 + ‖freqPt D.L k‖
  have hX0 : 0 < X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  set Lw := c * X ^ (-(2 * (β + ρ)))
  have hLw : 0 < Lw := by positivity
  have hB0 : Lw ≤ Bh D bβ N x 0 k := hlow N hNa x hx k
  have hB : |Bh D bβ N x j k| ≤ Cj * X ^ (-(2 * (β - ρ) + γ j - η)) := by
    have := hCj N hNb x hx 0 (by norm_num) k hk
    simp only [iteratedDeriv_zero] at this
    exact this
  have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le hLw hB0
  rw [abs_div, abs_of_pos hpos]
  calc |Bh D bβ N x j k| / Bh D bβ N x 0 k ≤ Cj * X ^ (-(2 * (β - ρ) + γ j - η)) / Lw :=
        div_le_div₀ (by positivity) hB hLw hB0
    _ = Cj / c * X ^ (2 * (β + ρ) - (2 * (β - ρ) + γ j - η)) := rpow_div_lower hX0 hc
    _ = _ := by congr 2; ring

/-- **Envelope mass**: `∑_{𝒦_N}((1+|k|)^{-γ_j+κ})² ≤ B(1+cπ/h)^{2κ}D_{jj}` eventually. -/
theorem env_sq_sum_le (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {κ : ℝ} (hκ : 0 ≤ κ) (j : Fin (J + 1)) :
    ∃ B, ∀ᶠ N in atTop, ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-(γ j) + κ)) ^ 2 ≤
      B * (1 + D.c * π / D.h N) ^ (2 * κ) * gramDiag (D.K N) (aE D bβ N μ β) j.castSucc := by
  have hL := Mo.design.L_pos
  have hK0 := Mo.design.K0_pos
  have hr := Mo.diagRate_of_pos (Mo.gridRegJ.toRestJ2 Mo).diag_rate_pos
  have hγj : 0 ≤ γ j := Mo.gamma_nonneg j
  have hγd : 2 * γ j ≤ d := by have := Mo.gamma_le j; linarith
  obtain ⟨B, hB⟩ := env_mass_freqSet Mo.d_pos hL hK0 hγj hγd (Nh_tendsto Mo) (Mo.envRate_le hr j)
  refine ⟨B, ?_⟩
  filter_upwards [hB] with N hN
  set Rn := D.c * π / D.h N
  have hR0 : 0 ≤ Rn := div_nonneg (mul_nonneg Mo.design.c_pos.le Real.pi_pos.le) (Mo.design.h_pos N).le
  have hk : ∀ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-(γ j) + κ)) ^ 2 ≤
      1 ^ 2 * (1 + Rn) ^ (2 * κ) * (‖freqPt D.L k‖ ^ (-(2 * γ j)) / 1) := by
    intro k hk
    have hn : 0 < ‖freqPt D.L k‖ := by
      have hk' : k ∈ (withBasis D (bβ β)).K N := hk
      rw [Mo.K_eq, GaussianLean.mem_freqSet hL] at hk'; exact lt_of_lt_of_le hK0 hk'.2.1
    have hkR : ‖freqPt D.L k‖ ≤ Rn := Mo.norm_freq_le hk
    have h1 := g1_term_le (Cg := 1) (D0 := 1) one_pos hγj hκ hn hkR
    rw [Real.sqrt_one, inv_one, one_mul, one_mul] at h1
    exact h1
  refine (Finset.sum_le_sum hk).trans ?_
  simp only [div_one, one_pow, one_mul]
  rw [← Finset.mul_sum]
  have e : gramDiag (D.K N) (aE D bβ N μ β) j.castSucc =
      gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j :=
    gramDiag_aE_castSucc D bβ μ β N j
  rw [e]
  have hK := Mo.K_eq N
  simp only [Nh] at hN
  have hs : ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j)) ≤
      B * gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j := hN
  calc (1 + Rn) ^ (2 * κ) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j))
      ≤ (1 + Rn) ^ (2 * κ) * (B * gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- **The deterministic rate of the `(Δμ)` bound**: `|r_N|·D_{jj}^{-1/2}∑_{𝒦_N}(1+|k|)^{-γ_j+κ} ≤ C N^{3d/8+κ}`
eventually (Cauchy–Schwarz, `#𝒦_N ≤ (L/π+1)^d(1+N)^d`, `env_sq_sum_le`, `r_N²(1+N)^{d/4} → 0`). -/
theorem det_rate (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {κ : ℝ} (hκ : 0 ≤ κ) (j : Fin (J + 1)) :
    ∃ C, ∀ᶠ N in atTop, |pilotRateH D N| * ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc))⁻¹ *
      ∑ k ∈ D.K N, (1 + ‖freqPt D.L k‖) ^ (-(γ j) + κ)) ≤ C * Nh D N ^ (3 * (d : ℝ) / 8 + κ) := by
  have hL := Mo.design.L_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  obtain ⟨B, hB⟩ := env_sq_sum_le (μ := μ) R Mo A hκ j
  set a := 3 * (d : ℝ) / 8 + κ
  set m := D.L / π + 1
  have hm : 0 ≤ m := add_nonneg (div_nonneg hL.le Real.pi_pos.le) zero_le_one
  set C₀ := |B| * m ^ d * 2 ^ (2 * a)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨Real.sqrt C₀, ?_⟩
  have hr := pilotRateH_sq_mul_tendsto Mo (a := (d : ℝ) / 4) (by positivity) (by linarith)
  filter_upwards [hB, hr.eventually (Iic_mem_nhds one_pos), (aE_diag_tendsto R Mo A j.castSucc).eventually_gt_atTop 0,
    (Nh_tendsto Mo).eventually_ge_atTop 1] with N hBN hrN hDN hRN
  set Rn := D.c * π / D.h N
  have hRe : Nh D N = Rn := rfl
  rw [hRe] at hRN ⊢
  have hR0 : 0 ≤ Rn := by linarith
  set Dj := gramDiag (D.K N) (aE D bβ N μ β) j.castSucc
  set S := ∑ k ∈ D.K N, (1 + ‖freqPt D.L k‖) ^ (-(γ j) + κ)
  set r := pilotRateH D N
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hL0 : 0 ≤ |r| * ((Real.sqrt Dj)⁻¹ * S) := by positivity
  -- the card bound
  have hcard : ((D.K N).card : ℝ) ≤ m ^ d * (1 + Rn) ^ (d : ℝ) := by
    have h := GaussianLean.TaperGrid.card_lat_le_of_norm_le hL hR0 (T := D.K N) fun k hk => Mo.norm_freq_le hk
    refine h.trans ?_
    rw [Real.rpow_natCast, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    show Rn * D.L / π + 1 ≤ (D.L / π + 1) * (1 + Rn)
    have : Rn * D.L / π = D.L / π * Rn := by ring
    rw [this]; nlinarith [div_nonneg hL.le Real.pi_pos.le]
  have hCS : S ^ 2 ≤ (D.K N).card * ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-(γ j) + κ)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hX : 1 ≤ 1 + Rn := by linarith
  have hsq : (|r| * ((Real.sqrt Dj)⁻¹ * S)) ^ 2 ≤ C₀ * (Rn ^ a) ^ 2 := by
    have e1 : (|r| * ((Real.sqrt Dj)⁻¹ * S)) ^ 2 = r ^ 2 * S ^ 2 / Dj := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hDN.le, sq_abs]; ring
    rw [e1, div_le_iff₀ hDN]
    have h1 : r ^ 2 * S ^ 2 ≤ r ^ 2 * ((D.K N).card * (|B| * (1 + Rn) ^ (2 * κ) * Dj)) := by
      refine mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left (hBN.trans ?_) (by positivity)))
        (sq_nonneg _)
      gcongr; exact le_abs_self B
    refine h1.trans ?_
    have h2 : r ^ 2 * ((D.K N).card * (|B| * (1 + Rn) ^ (2 * κ) * Dj)) ≤
        r ^ 2 * (m ^ d * (1 + Rn) ^ (d : ℝ) * (|B| * (1 + Rn) ^ (2 * κ) * Dj)) := by gcongr
    refine h2.trans (le_of_eq_of_le
      (b := |B| * m ^ d * Dj * (r ^ 2 * (1 + Rn) ^ ((d : ℝ) / 4)) * (1 + Rn) ^ (2 * a)) ?_ ?_)
    · have e : (1 + Rn) ^ (d : ℝ) * (1 + Rn) ^ (2 * κ) = (1 + Rn) ^ ((d : ℝ) / 4) * (1 + Rn) ^ (2 * a) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; simp only [a]; ring
      calc r ^ 2 * (m ^ d * (1 + Rn) ^ (d : ℝ) * (|B| * (1 + Rn) ^ (2 * κ) * Dj))
          = |B| * m ^ d * Dj * r ^ 2 * ((1 + Rn) ^ (d : ℝ) * (1 + Rn) ^ (2 * κ)) := by ring
        _ = _ := by rw [e]; ring
    · have h3 : (1 + Rn) ^ (2 * a) ≤ (2 * Rn) ^ (2 * a) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      have h4 : (2 * Rn) ^ (2 * a) = 2 ^ (2 * a) * (Rn ^ a) ^ 2 := by
        rw [Real.mul_rpow (by norm_num) hR0, ← Real.rpow_natCast, ← Real.rpow_mul hR0]; congr 2; push_cast; ring
      have hrN' : r ^ 2 * (1 + Rn) ^ ((d : ℝ) / 4) ≤ 1 := hrN
      have hp : 0 ≤ |B| * m ^ d * Dj := by positivity
      calc |B| * m ^ d * Dj * (r ^ 2 * (1 + Rn) ^ ((d : ℝ) / 4)) * (1 + Rn) ^ (2 * a)
          ≤ |B| * m ^ d * Dj * 1 * (2 ^ (2 * a) * (Rn ^ a) ^ 2) := by
            rw [← h4]; gcongr
        _ = C₀ * (Rn ^ a) ^ 2 * Dj := by simp only [C₀]; ring
  have hRa : 0 ≤ Rn ^ a := Real.rpow_nonneg hR0 _
  calc |r| * ((Real.sqrt Dj)⁻¹ * S) = Real.sqrt ((|r| * ((Real.sqrt Dj)⁻¹ * S)) ^ 2) := (Real.sqrt_sq hL0).symm
    _ ≤ Real.sqrt (C₀ * (Rn ^ a) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C₀ * Rn ^ a := by rw [Real.sqrt_mul hC₀, Real.sqrt_sq hRa]

end Microergodic.C5b
