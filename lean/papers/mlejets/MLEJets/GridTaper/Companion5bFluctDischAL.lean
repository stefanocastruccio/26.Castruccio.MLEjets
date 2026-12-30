import MLEJets.GridTaper.Companion5bFluctDischA
/-!
# Companion Theorem 5(b), HSs step (d): part (A), the `β`-coordinate, from the model alone

Where `B_0(k;b) ≠ 0` and `∂_βB_j = Bit 1` (on the open set `{b ∈ 𝓑, d < 2b}`), the last coordinate of `w_k(b)` is
`B_0(k;β)F_0(b)/B_0(k;b)² - a^e_{k,β}` with `F_r = ∑_jμ_j∂^{r+1}B_j + c₀∂^rB_0` (`wK_last_eq`). Its jets are
`B_0(β)·qd1`, `B_0(β)·qd2` (`hasDerivAt_FL`, `HasDerivAt.congr_of_eventuallyEq`), bounded on the pilot window by
`κ(∑|μ_j| + 2|μ_0|)(1+log(1+N))^{r+1}` (`env_window`, `|c₀| ≤ 2|μ_0|(1+log(1+N))` once `N ≥ 1`). Then (A2) with
`s_N ≍ (1+log(1+N))²` (`card_K_le_gramDiag_last`, `rate_log2_tendsto`) and (A3) in bounded form (`card_K_le`,
`rate_log3_le`):

* **`flucA_last_littleOP`**: part (A), coordinate `β`, is `o_P(1)`;
* **`flucA_littleOP`**: part (A), every coordinate.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The numerator jets of the `β`-coordinate: `F_r = ∑_jμ_j∂^{r+1}B_j + c₀∂^rB_0`. -/
def FL (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (N r : ℕ)
    (k : Fin d → ℤ) (x : ℝ) : ℝ :=
  ∑ j, μ j * Bit D bβ N (r + 1) j k x + cTrue D μ N * Bit D bβ N r 0 k x

lemma wK_last_eq (N : ℕ) (b : ℝ) (k : Fin d → ℤ) (hdB : ∀ j, dBh D bβ N b j k = Bit D bβ N 1 j k b) :
    wK D bβ μ β N b k (Fin.last (J + 1)) =
      Bh D bβ N β 0 k * (FL D bβ μ N 0 k b / Bit D bβ N 0 0 k b ^ 2) -
        aE D bβ N μ β k (Fin.last (J + 1)) := by
  simp only [wK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Qc_gradm_last, nuK, hdB, FL, zero_add,
    ← Bh_eq_Bit]
  rw [← Finset.sum_div]
  by_cases h : Bh D bβ N b 0 k = 0
  · simp [h]
  · field_simp

lemma hasDerivAt_FL (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {x : ℝ} (hx : x ∈ Ioo lo hi)
    (hd : (d : ℝ) < 2 * x) (N r : ℕ) (hr : r ≤ 1) (k : Fin d → ℤ) :
    HasDerivAt (FL D bβ μ N r k) (FL D bβ μ N (r + 1) k x) x := by
  have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun j y => μ j * Bit D bβ N (r + 1) j k y)
    (A' := fun j => μ j * Bit D bβ N (r + 1 + 1) j k x) fun j _ =>
      (hasDerivAt_Bit (D := D) A hγ hx hd N (r + 1) (by omega) j k).const_mul (μ j)
  have h2 := (hasDerivAt_Bit (D := D) A hγ hx hd N r (by omega) 0 k).const_mul (cTrue D μ N)
  have h := h1.add h2
  have e : FL D bβ μ N r k = (fun y => ∑ j, μ j * Bit D bβ N (r + 1) j k y) + fun y =>
      cTrue D μ N * Bit D bβ N r 0 k y := by
    funext y; simp [FL]
  rw [e]
  convert h using 1 <;> (try funext y) <;> simp [FL, Finset.sum_apply]

/-- **Part (A), coordinate `β`, is `o_P(1)`.** -/
theorem flucA_last_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) (Fin.last (J + 1)))
      1 := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hγ0 : γ 0 = 0 := Mo.gamma_zero
  obtain ⟨C, c, hC, hc, hE⟩ := env_window Mo A
  set Xf : (Fin d → ℤ) → ℝ := fun k => 1 + ‖freqPt D.L k‖
  set LN : ℕ → ℝ := fun N => 1 + Real.log (1 + Nh D N)
  have hLN1 : ∀ N, 1 ≤ LN N := one_le_LN Mo
  set Sμ := ∑ j, |μ j|
  have hSμ : 0 ≤ Sμ := Finset.sum_nonneg fun j _ => abs_nonneg _
  set K := Sμ + 2 * |μ 0|
  have hK : 0 ≤ K := by positivity
  set κ1 := C ^ 2 / c ^ 2 * (1 + 2 * (C / c) + 0 * (C / c) ^ 2)
  set κ2 := C ^ 2 / c ^ 2 * (1 + 6 * (C / c) + 6 * (C / c) ^ 2)
  have hκ1 : 0 ≤ κ1 := by positivity
  have hκ2 : 0 ≤ κ2 := by positivity
  set F : ℕ → (Fin d → ℤ) → ℕ → ℝ → ℝ := fun N k r => FL D bβ μ N r k
  set G : ℕ → (Fin d → ℤ) → ℕ → ℝ → ℝ := fun N k r => Bit D bβ N r 0 k
  set w1 : ℕ → (Fin d → ℤ) → ℝ → ℝ := fun N k x =>
    Bh D bβ N β 0 k * qd1 (F N k 0) (F N k 1) (G N k 0) (G N k 1) x
  set w2 : ℕ → (Fin d → ℤ) → ℝ → ℝ := fun N k x =>
    Bh D bβ N β 0 k * qd2 (F N k 0) (F N k 1) (F N k 2) (G N k 0) (G N k 1) (G N k 2) x
  set W : ℕ → (Fin d → ℤ) → ℝ := fun N _ => κ2 * K * LN N ^ 3
  have hpt : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (fun b => wK D bβ μ β N b k (Fin.last (J + 1))) (w1 N k x) x ∧
      HasDerivAt (w1 N k) (w2 N k x) x ∧ |w2 N k x| ≤ W N k ∧
      |w1 N k x| ≤ κ1 * K * LN N ^ 2 := by
    filter_upwards [hE, (Nh_tendsto Mo).eventually_ge_atTop 1] with N hN hN1 k hk x hx
    obtain ⟨hxI, hxd, hB, hlow⟩ := hN k hk x hx
    obtain ⟨-, -, hBβ, -⟩ := hN k hk β (by simp)
    set X := Xf k
    have hX1 : 1 ≤ X := by simp only [X, Xf]; linarith [norm_nonneg (freqPt D.L k)]
    have hX0 : 0 < X := by linarith
    set p := X ^ (-(2 * β))
    have hp : 0 < p := Real.rpow_pos_of_pos hX0 _
    set Lk := 1 + Real.log X
    have hLk : 1 ≤ Lk := one_le_logX k
    have hLN : Lk ≤ LN N := logX_le_LN Mo hk
    have hG0 : c * p ≤ G N k 0 x := by simp only [G, ← Bh_eq_Bit]; exact hlow
    have hGpos : 0 < G N k 0 x := (mul_pos hc hp).trans_le hG0
    have hd := fun r (hr : r ≤ 2) j => hasDerivAt_Bit (D := D) A hγ hxI hxd N r hr j k
    have hBp : ∀ j r, r ≤ 3 → |Bit D bβ N r j k x| ≤ C * p * Lk ^ r := fun j r hr => by
      have h := hB j r hr
      rw [rpow_split hX0] at h
      have h1 : X ^ (-(γ j)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (neg_nonpos.2 (hγ j))
      refine h.trans ?_
      have : 0 ≤ Lk ^ r := by positivity
      calc C * (X ^ (-(2 * β)) * X ^ (-(γ j))) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r
          = C * p * Lk ^ r * X ^ (-(γ j)) := by simp only [p, Lk, X, Xf]; ring
        _ ≤ C * p * Lk ^ r * 1 := by gcongr
        _ = _ := mul_one _
    have hc0 : |cTrue D μ N| ≤ 2 * |μ 0| * LN N := by
      have hl0 : 0 ≤ Real.log (Nh D N) := Real.log_nonneg hN1
      have hl1 : Real.log (Nh D N) ≤ Real.log (1 + Nh D N) := Real.log_le_log (by linarith) (by linarith)
      have hl2 : 0 ≤ Real.log (1 + Nh D N) := Real.log_nonneg (by linarith)
      simp only [cTrue, abs_mul, abs_two, abs_of_nonneg hl0, LN]
      have : 0 ≤ 2 * |μ 0| := by positivity
      nlinarith
    have hFb : ∀ r, r ≤ 2 → |F N k r x| ≤ C * (p * (K * LN N)) * Lk ^ r := fun r hr => by
      have hCp : 0 ≤ C * p * Lk ^ r := by positivity
      simp only [F, FL]
      calc |∑ j, μ j * Bit D bβ N (r + 1) j k x + cTrue D μ N * Bit D bβ N r 0 k x|
          ≤ |∑ j, μ j * Bit D bβ N (r + 1) j k x| + |cTrue D μ N * Bit D bβ N r 0 k x| := abs_add_le _ _
        _ ≤ ∑ j, |μ j| * (C * p * Lk ^ (r + 1)) + 2 * |μ 0| * LN N * (C * p * Lk ^ r) := by
            refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBp j (r + 1) (by omega)) (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul hc0 (hBp 0 r (by omega)) (abs_nonneg _) (by have := hLN1 N; positivity)
        _ = C * p * Lk ^ r * (Sμ * Lk + 2 * |μ 0| * LN N) := by
            rw [← Finset.sum_mul]; simp only [Sμ]; ring
        _ ≤ C * p * Lk ^ r * (Sμ * LN N + 2 * |μ 0| * LN N) := by gcongr
        _ = C * (p * (K * LN N)) * Lk ^ r := by simp only [K]; ring
    have hGb : ∀ r, r ≤ 3 → |G N k r x| ≤ C * p * Lk ^ r := fun r hr => hBp 0 r hr
    have hKb : |Bh D bβ N β 0 k| ≤ C * p := by
      have := hBβ 0 0 (by norm_num); rw [hγ0, add_zero, pow_zero, mul_one, ← Bh_eq_Bit] at this; exact this
    have hK0 : 0 ≤ Bh D bβ N β 0 k := (Bh0_pos_of_mem Mo A hγ A.mem (by linarith [Mo.two_beta]) N k).le
    have hKa : Bh D bβ N β 0 k ≤ C * p := (le_abs_self _).trans hKb
    have hF1 := abs_qd1_le (F := F N k 0) (F1 := F N k 1) (G := G N k 0) (G1 := G N k 1) (mul_pos hc hp) hG0
      (by simpa using hFb 0 (by norm_num)) (by simpa using hFb 1 (by norm_num)) (by simpa using hGb 1 (by norm_num))
    have hF2 := abs_qd2_le (F := F N k 0) (F1 := F N k 1) (F2 := F N k 2) (G := G N k 0) (G1 := G N k 1)
      (G2 := G N k 2) (mul_pos hc hp) hG0 (by simpa using hFb 0 (by norm_num))
      (by simpa using hFb 1 (by norm_num)) (hFb 2 (by norm_num)) (by simpa using hGb 1 (by norm_num))
      (hGb 2 (by norm_num))
    have hFd := fun r (hr : r ≤ 1) => hasDerivAt_FL (D := D) (μ := μ) A hγ hxI hxd N r hr k
    have hKL : 0 ≤ K * LN N := mul_nonneg hK (by linarith [hLN1 N])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := ((hasDerivAt_div_sq (hFd 0 (by norm_num)) (hd 0 (by norm_num) 0) hGpos.ne').const_mul
        (Bh D bβ N β 0 k)).sub_const (aE D bβ N μ β k (Fin.last (J + 1)))
      have hU : IsOpen (Ioo lo hi ∩ {b : ℝ | (d : ℝ) < 2 * b}) :=
        isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds ⟨hxI, hxd⟩] with b hb
      exact wK_last_eq N b k fun j => dBh_eq_Bit A hγ hb.1 hb.2 N j k
    · exact (hasDerivAt_qd1 (hFd 0 (by norm_num)) (hFd 1 (by norm_num)) (hd 0 (by norm_num) 0)
        (hd 1 (by norm_num) 0) hGpos.ne').const_mul (Bh D bβ N β 0 k)
    · simp only [w2, W, abs_mul, abs_of_nonneg hK0]
      calc Bh D bβ N β 0 k * |qd2 (F N k 0) (F N k 1) (F N k 2) (G N k 0) (G N k 1) (G N k 2) x|
          ≤ C * p * (C * (p * (K * LN N)) / (c * p) ^ 2 *
              (1 + 6 * (C * p) / (c * p) + 6 * (C * p) ^ 2 / (c * p) ^ 2) * Lk ^ 2) :=
            mul_le_mul hKa hF2 (abs_nonneg _) (by positivity)
        _ = κ2 * (K * LN N) * Lk ^ 2 := by rw [← mul_assoc, env_alg hc hp]
        _ ≤ κ2 * (K * LN N) * LN N ^ 2 := by gcongr
        _ = κ2 * K * LN N ^ 3 := by ring
    · simp only [w1, abs_mul, abs_of_nonneg hK0]
      calc Bh D bβ N β 0 k * |qd1 (F N k 0) (F N k 1) (G N k 0) (G N k 1) x|
          ≤ C * p * (C * (p * (K * LN N)) / (c * p) ^ 2 * (1 + 2 * (C * p) / (c * p)) * Lk) :=
            mul_le_mul hKa hF1 (abs_nonneg _) (by positivity)
        _ = C * p * (C * (p * (K * LN N)) / (c * p) ^ 2 *
              (1 + 2 * (C * p) / (c * p) + 0 * (C * p) ^ 2 / (c * p) ^ 2)) * Lk := by ring
        _ = κ1 * (K * LN N) * Lk := by rw [env_alg hc hp]
        _ ≤ κ1 * (K * LN N) * LN N := by gcongr
        _ = κ1 * K * LN N ^ 2 := by ring
  -- the Gram diagonal and the size of `𝒦_N`
  have hpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) :=
    (aE_diag_tendsto R Mo A (Fin.last (J + 1))).eventually_gt_atTop 0
  obtain ⟨Ck, hCk⟩ := card_K_le_gramDiag_last (μ := μ) R Mo A
  obtain ⟨Br, hBr⟩ := rate_log3_le Mo
  set Ck' := max Ck 0
  have hCk' : 0 ≤ Ck' := le_max_right _ _
  set md := (D.L / π + 1) ^ d
  have hmd : 0 ≤ md := pow_nonneg (add_nonneg (div_nonneg Mo.design.L_pos.le Real.pi_pos.le) zero_le_one) d
  set a := Real.sqrt Ck' * (κ1 * K)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hκ1 hK)
  set s : ℕ → ℝ := fun N => (a + 1) * LN N ^ 2
  -- `cl·#𝒦 ≤ √(C m^d)(1+N)^{d/2}`
  have hcard : ∀ᶠ N in atTop, ∀ cl : ℝ, 0 ≤ cl →
      cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) = 1 →
      ((D.K N).card : ℝ) * cl ^ 2 ≤ Ck' ∧
      cl * (D.K N).card ≤ Real.sqrt (Ck' * md) * (1 + Nh D N) ^ ((d : ℝ) / 2) := by
    filter_upwards [hCk] with N hN cl hcl0 hcl
    have hDl : ((D.K N).card : ℝ) ≤ Ck' * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) := by
      refine hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      by_contra hneg
      rw [not_le] at hneg
      have : cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
      linarith
    have hc0 : (0 : ℝ) ≤ (D.K N).card := Nat.cast_nonneg _
    have h1 : ((D.K N).card : ℝ) * cl ^ 2 ≤ Ck' := by
      calc ((D.K N).card : ℝ) * cl ^ 2
          ≤ Ck' * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) * cl ^ 2 :=
            mul_le_mul_of_nonneg_right hDl (sq_nonneg _)
        _ = Ck' * (cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))) := by ring
        _ = Ck' := by rw [hcl, mul_one]
    refine ⟨h1, ?_⟩
    have hN0 : 0 ≤ 1 + Nh D N := by linarith [Nh_pos Mo N]
    set Q := Real.sqrt (Ck' * md) * (1 + Nh D N) ^ ((d : ℝ) / 2)
    have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN0 _)
    have hsq : (cl * (D.K N).card) ^ 2 ≤ Q ^ 2 := by
      have e2 : ((1 + Nh D N) ^ ((d : ℝ) / 2)) ^ 2 = (1 + Nh D N) ^ (d : ℝ) := by
        rw [← Real.rpow_mul_natCast hN0]; congr 1; push_cast; ring
      calc (cl * (D.K N).card) ^ 2 = ((D.K N).card * cl ^ 2) * (D.K N).card := by ring
        _ ≤ Ck' * (md * (1 + Nh D N) ^ (d : ℝ)) :=
            mul_le_mul h1 (card_K_le Mo N) hc0 hCk'
        _ = Q ^ 2 := by
            simp only [Q]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hCk' hmd), e2]; ring
    calc cl * (D.K N).card = Real.sqrt ((cl * (D.K N).card) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg hcl0 hc0)).symm
      _ ≤ Real.sqrt (Q ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Q := Real.sqrt_sq hQ
  refine flucA_coord_littleOP_ev Mo ξ hξ βt hβ (Fin.last (J + 1)) w1 w2 W s
    (B := κ2 * K * Real.sqrt (Ck' * md) * Br)
    (hpt.mono fun N h k hk x hx => (h k hk x hx).1) (hpt.mono fun N h k hk x hx => (h k hk x hx).2.1)
    (hpt.mono fun N h k hk x hx => (h k hk x hx).2.2.1)
    (fun N k _ => by have := hLN1 N; positivity)
    (Eventually.of_forall fun N => by have := hLN1 N; positivity) ?_ ?_ ?_
  · -- (A2)
    filter_upwards [hpt, hpos, hcard] with N h hD hcN
    set cl := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹
    have hcl : cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) = 1 := by
      simp only [cl, inv_pow, Real.sq_sqrt hD.le]; field_simp
    have hcl0 : 0 ≤ cl := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hk1 := (hcN cl hcl0 hcl).1
    calc ∑ k ∈ D.K N, (cl * w1 N k β) ^ 2
        ≤ ∑ k ∈ D.K N, cl ^ 2 * (κ1 * K * LN N ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := (h k hk β (by simp)).2.2.2
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ((D.K N).card * cl ^ 2) * (κ1 * K * LN N ^ 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Ck' * (κ1 * K * LN N ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg _)
      _ = (a * LN N ^ 2) ^ 2 := by
          have := Real.sq_sqrt hCk'
          simp only [a]; linear_combination (-(κ1 * K * LN N ^ 2) ^ 2) * this
      _ ≤ s N ^ 2 := by
          simp only [s]
          have := hLN1 N
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  · -- `r_N s_N = O(1)`
    refine Asymptotics.IsBigO.of_bound (a + 1) ?_
    filter_upwards [(rate_log2_tendsto Mo).eventually (Iic_mem_nhds one_pos)] with N hN
    have hN' : |pilotRateH D N| * LN N ^ 2 ≤ 1 := hN
    simp only [s, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ a + 1 by linarith), abs_of_nonneg (show 0 ≤ LN N ^ 2 by positivity)]
    calc |pilotRateH D N| * ((a + 1) * LN N ^ 2) = (a + 1) * (|pilotRateH D N| * LN N ^ 2) := by ring
      _ ≤ (a + 1) * 1 := mul_le_mul_of_nonneg_left hN' (by linarith)
      _ = a + 1 := mul_one _
  · -- (A3), bounded form
    filter_upwards [hpos, hcard, hBr] with N hD hcN hBrN
    set cl := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹
    have hcl : cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1)) = 1 := by
      simp only [cl, inv_pow, Real.sq_sqrt hD.le]; field_simp
    have hcl0 : 0 ≤ cl := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hk2 := (hcN cl hcl0 hcl).2
    have hm : 0 ≤ κ2 * K := mul_nonneg hκ2 hK
    have hL3 : 0 ≤ pilotRateH D N ^ 2 * LN N ^ 3 := by have := hLN1 N; positivity
    have e : pilotRateH D N ^ 2 * ∑ k ∈ D.K N, cl * W N k =
        κ2 * K * (cl * (D.K N).card) * (pilotRateH D N ^ 2 * LN N ^ 3) := by
      simp only [W]; rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [e]
    calc κ2 * K * (cl * (D.K N).card) * (pilotRateH D N ^ 2 * LN N ^ 3)
        ≤ κ2 * K * (Real.sqrt (Ck' * md) * (1 + Nh D N) ^ ((d : ℝ) / 2)) * (pilotRateH D N ^ 2 * LN N ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hm) hL3
      _ = κ2 * K * Real.sqrt (Ck' * md) *
            (pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)) ^ 3) := by
          simp only [LN]; ring
      _ ≤ κ2 * K * Real.sqrt (Ck' * md) * Br :=
          mul_le_mul_of_nonneg_left hBrN (mul_nonneg hm (Real.sqrt_nonneg _))

/-- **Part (A) of step (d), every coordinate, from the model alone.** -/
theorem flucA_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (l : Fin (J + 2)) :
    IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l) 1 :=
  Fin.lastCases (flucA_last_littleOP R Mo A ξ hξ βt hβ) (fun i => flucA_cast_littleOP R Mo A ξ hξ βt hβ i) l

end Microergodic.C5b
