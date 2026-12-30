import MLEJets.GridTaper.Companion5bFluctEnv
/-!
# Companion Theorem 5(b), HSs step (d): part (A), coordinates `i ≤ J`, from the model alone

`w_k(b)_i = B_0(k;β)B_i(k;b)/B_0(k;b)² - a_i(k)` (`wK_cast_eq`); its explicit derivatives are
`B_0(β)·qd1`, `B_0(β)·qd2` of `F = B_i`, `G = B_0` (`hasDerivAt_div_sq`, `hasDerivAt_qd1`), bounded on the pilot
window by `κ X^{-γ_i}(1+log(1+N))^r` (`env_window`, `abs_qd1_le`, `abs_qd2_le`). Then (A2) with
`s_N = C(1+log(1+N))` (`env_sq_sum_le`, `rate_small`) and (A3) in bounded form (`det_sum_le`, `rate_small`):

* **`flucA_cast_littleOP`**: part (A), coordinate `i.castSucc`, is `o_P(1)`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

lemma wK_cast_eq (N : ℕ) (b : ℝ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    wK D bβ μ β N b k i.castSucc =
      Bh D bβ N β 0 k * (Bit D bβ N 0 i k b / Bit D bβ N 0 0 k b ^ 2) - aE D bβ N μ β k i.castSucc := by
  simp only [wK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Qc_gradm_cast, nuK, ← Bh_eq_Bit]
  rw [div_mul_div_comm, mul_div_assoc, sq]

/-- Exponent bookkeeping: `Cp·(C p q)/(cp)²·(1 + a·Cp/(cp) + a'(Cp)²/(cp)²) = (C²/c²)(1 + aC/c + a'(C/c)²) q`. -/
lemma env_alg {C c p q a a' : ℝ} (hc : 0 < c) (hp : 0 < p) :
    C * p * ((C * (p * q)) / (c * p) ^ 2 * (1 + a * (C * p) / (c * p) + a' * (C * p) ^ 2 / (c * p) ^ 2)) =
      C ^ 2 / c ^ 2 * (1 + a * (C / c) + a' * (C / c) ^ 2) * q := by
  field_simp

lemma rpow_split {X s t : ℝ} (hX : 0 < X) : X ^ (-(s + t)) = X ^ (-s) * X ^ (-t) := by
  rw [neg_add, Real.rpow_add hX]

/-- **Part (A), coordinate `i ≤ J`, is `o_P(1)`.** -/
theorem flucA_cast_littleOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (i : Fin (J + 1)) :
    IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) i.castSucc) 1 := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hγ0 : γ 0 = 0 := Mo.gamma_zero
  obtain ⟨C, c, hC, hc, hE⟩ := env_window Mo A
  set Xf : (Fin d → ℤ) → ℝ := fun k => 1 + ‖freqPt D.L k‖
  set LN : ℕ → ℝ := fun N => 1 + Real.log (1 + Nh D N)
  set κ1 := C ^ 2 / c ^ 2 * (1 + 2 * (C / c) + 0 * (C / c) ^ 2)
  set κ2 := C ^ 2 / c ^ 2 * (1 + 6 * (C / c) + 6 * (C / c) ^ 2)
  have hκ1 : 0 ≤ κ1 := by positivity
  have hκ2 : 0 ≤ κ2 := by positivity
  set F : ℕ → (Fin d → ℤ) → ℕ → ℝ → ℝ := fun N k r => Bit D bβ N r i k
  set G : ℕ → (Fin d → ℤ) → ℕ → ℝ → ℝ := fun N k r => Bit D bβ N r 0 k
  set w1 : ℕ → (Fin d → ℤ) → ℝ → ℝ := fun N k x =>
    Bh D bβ N β 0 k * qd1 (F N k 0) (F N k 1) (G N k 0) (G N k 1) x
  set w2 : ℕ → (Fin d → ℤ) → ℝ → ℝ := fun N k x =>
    Bh D bβ N β 0 k * qd2 (F N k 0) (F N k 1) (F N k 2) (G N k 0) (G N k 1) (G N k 2) x
  set W : ℕ → (Fin d → ℤ) → ℝ := fun N k => κ2 * Xf k ^ (-(γ i)) * LN N ^ 2
  -- pointwise facts on the window
  have hpt : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (fun b => wK D bβ μ β N b k i.castSucc) (w1 N k x) x ∧
      HasDerivAt (w1 N k) (w2 N k x) x ∧ |w2 N k x| ≤ W N k ∧
      |w1 N k x| ≤ κ1 * Xf k ^ (-(γ i)) * LN N := by
    filter_upwards [hE] with N hN k hk x hx
    obtain ⟨hxI, hxd, hB, hlow⟩ := hN k hk x hx
    obtain ⟨-, -, hBβ, -⟩ := hN k hk β (by simp)
    set X := Xf k
    have hX0 : 0 < X := by simp only [X, Xf]; linarith [norm_nonneg (freqPt D.L k)]
    set p := X ^ (-(2 * β))
    have hp : 0 < p := Real.rpow_pos_of_pos hX0 _
    set q := X ^ (-(γ i))
    have hq : 0 < q := Real.rpow_pos_of_pos hX0 _
    set Lk := 1 + Real.log X
    have hLk : 1 ≤ Lk := one_le_logX k
    have hLN : Lk ≤ LN N := logX_le_LN Mo hk
    have hG0 : c * p ≤ G N k 0 x := by simp only [G, ← Bh_eq_Bit]; exact hlow
    have hGpos : 0 < G N k 0 x := (mul_pos hc hp).trans_le hG0
    have hd := fun r (hr : r ≤ 2) j => hasDerivAt_Bit (D := D) A hγ hxI hxd N r hr j k
    have hFb : ∀ r, r ≤ 3 → |F N k r x| ≤ (C * (p * q)) * Lk ^ r := fun r hr => by
      have := hB i r hr; rw [rpow_split hX0] at this; simpa only [F, mul_assoc] using this
    have hGb : ∀ r, r ≤ 3 → |G N k r x| ≤ (C * p) * Lk ^ r := fun r hr => by
      have := hB 0 r hr; rw [hγ0, add_zero] at this; simpa only [G] using this
    have hK : |Bh D bβ N β 0 k| ≤ C * p := by
      have := hBβ 0 0 (by norm_num); rw [hγ0, add_zero, pow_zero, mul_one, ← Bh_eq_Bit] at this; exact this
    have hK0 : 0 ≤ Bh D bβ N β 0 k := (Bh0_pos_of_mem Mo A hγ A.mem (by linarith [Mo.two_beta]) N k).le
    have hKa : Bh D bβ N β 0 k ≤ C * p := (le_abs_self _).trans hK
    have hF1 := abs_qd1_le (F := F N k 0) (F1 := F N k 1) (G := G N k 0) (G1 := G N k 1) (mul_pos hc hp) hG0
      (by simpa using hFb 0 (by norm_num)) (by simpa using hFb 1 (by norm_num)) (by simpa using hGb 1 (by norm_num))
    have hF2 := abs_qd2_le (F := F N k 0) (F1 := F N k 1) (F2 := F N k 2) (G := G N k 0) (G1 := G N k 1)
      (G2 := G N k 2) (mul_pos hc hp) hG0 (by simpa using hFb 0 (by norm_num))
      (by simpa using hFb 1 (by norm_num)) (hFb 2 (by norm_num)) (by simpa using hGb 1 (by norm_num))
      (hGb 2 (by norm_num))
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := ((hasDerivAt_div_sq (hd 0 (by norm_num) i) (hd 0 (by norm_num) 0) hGpos.ne').const_mul
        (Bh D bβ N β 0 k)).sub_const (aE D bβ N μ β k i.castSucc)
      have e : (fun b => wK D bβ μ β N b k i.castSucc) = fun b =>
          Bh D bβ N β 0 k * (Bit D bβ N 0 i k b / Bit D bβ N 0 0 k b ^ 2) - aE D bβ N μ β k i.castSucc :=
        funext fun b => wK_cast_eq N b k i
      rw [e]; exact h
    · exact (hasDerivAt_qd1 (hd 0 (by norm_num) i) (hd 1 (by norm_num) i) (hd 0 (by norm_num) 0)
        (hd 1 (by norm_num) 0) hGpos.ne').const_mul (Bh D bβ N β 0 k)
    · simp only [w2, W, abs_mul, abs_of_nonneg hK0]
      calc Bh D bβ N β 0 k * |qd2 (F N k 0) (F N k 1) (F N k 2) (G N k 0) (G N k 1) (G N k 2) x|
          ≤ C * p * (C * (p * q) / (c * p) ^ 2 * (1 + 6 * (C * p) / (c * p) + 6 * (C * p) ^ 2 / (c * p) ^ 2) *
              Lk ^ 2) := mul_le_mul hKa hF2 (abs_nonneg _) (by positivity)
        _ = κ2 * q * Lk ^ 2 := by rw [← mul_assoc, env_alg hc hp]
        _ ≤ κ2 * q * LN N ^ 2 := by gcongr
    · simp only [w1, abs_mul, abs_of_nonneg hK0]
      calc Bh D bβ N β 0 k * |qd1 (F N k 0) (F N k 1) (G N k 0) (G N k 1) x|
          ≤ C * p * (C * (p * q) / (c * p) ^ 2 * (1 + 2 * (C * p) / (c * p)) * Lk) :=
            mul_le_mul hKa hF1 (abs_nonneg _) (by positivity)
        _ = C * p * (C * (p * q) / (c * p) ^ 2 * (1 + 2 * (C * p) / (c * p) + 0 * (C * p) ^ 2 / (c * p) ^ 2))
              * Lk := by ring
        _ = κ1 * q * Lk := by rw [env_alg hc hp]
        _ ≤ κ1 * q * LN N := by gcongr
  -- the Gram diagonal
  have P0 := Mo.pgramInputs
  have hpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (aE D bβ N μ β) i.castSucc :=
    ((P0.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm).eventually_gt_atTop 0
  obtain ⟨B, hB⟩ := env_sq_sum_le (μ := μ) R Mo A le_rfl i
  obtain ⟨Cd, hCd⟩ := det_sum_le (μ := μ) R Mo A i
  set s : ℕ → ℝ := fun N => (κ1 * Real.sqrt (max B 0) + 1) * LN N
  refine flucA_coord_littleOP_ev Mo ξ hξ βt hβ i.castSucc w1 w2 W s (B := κ2 * max Cd 0)
    (hpt.mono fun N h k hk x hx => (h k hk x hx).1) (hpt.mono fun N h k hk x hx => (h k hk x hx).2.1)
    (hpt.mono fun N h k hk x hx => (h k hk x hx).2.2.1)
    (fun N k _ => by have := one_le_LN Mo N; positivity)
    (Eventually.of_forall fun N => by have := one_le_LN Mo N; positivity) ?_ ?_ ?_
  · -- (A2)
    filter_upwards [hpt, hpos, hB] with N h hD hBN
    set cl := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc))⁻¹
    have hcl : cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc = 1 := by
      simp only [cl, inv_pow, Real.sq_sqrt hD.le]; field_simp
    have hcl0 : 0 ≤ cl := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hLN1 := one_le_LN Mo N
    calc ∑ k ∈ D.K N, (cl * w1 N k β) ^ 2
        ≤ ∑ k ∈ D.K N, cl ^ 2 * (κ1 ^ 2 * LN N ^ 2) * (Xf k ^ (-(γ i) + 0)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := (h k hk β (by simp)).2.2.2
          rw [add_zero, mul_pow]
          have : w1 N k β ^ 2 ≤ (κ1 * Xf k ^ (-(γ i)) * LN N) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          calc cl ^ 2 * w1 N k β ^ 2 ≤ cl ^ 2 * (κ1 * Xf k ^ (-(γ i)) * LN N) ^ 2 :=
                mul_le_mul_of_nonneg_left this (sq_nonneg _)
            _ = _ := by ring
      _ = cl ^ 2 * (κ1 ^ 2 * LN N ^ 2) * ∑ k ∈ D.K N, (Xf k ^ (-(γ i) + 0)) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ cl ^ 2 * (κ1 ^ 2 * LN N ^ 2) * (max B 0 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) := by
          gcongr
          refine hBN.trans ?_
          rw [mul_zero, Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
      _ ≤ s N ^ 2 := by
          have hm : Real.sqrt (max B 0) ^ 2 = max B 0 := Real.sq_sqrt (le_max_right _ _)
          have ha : 0 ≤ κ1 * Real.sqrt (max B 0) := mul_nonneg hκ1 (Real.sqrt_nonneg _)
          calc cl ^ 2 * (κ1 ^ 2 * LN N ^ 2) * (max B 0 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc)
              = (κ1 * Real.sqrt (max B 0)) ^ 2 * LN N ^ 2 *
                  (cl ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) := by
                    rw [mul_pow κ1 (Real.sqrt (max B 0)) 2, hm]; ring
            _ = (κ1 * Real.sqrt (max B 0)) ^ 2 * LN N ^ 2 := by rw [hcl, mul_one]
            _ ≤ s N ^ 2 := by
                simp only [s]; rw [mul_pow (κ1 * Real.sqrt (max B 0) + 1)]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (by linarith) 2) (sq_nonneg _)
  · -- `r_N s_N = O(1)`
    refine Asymptotics.IsBigO.of_bound (κ1 * Real.sqrt (max B 0) + 1) ?_
    filter_upwards [rate_small Mo one_pos] with N hN
    have ha : 0 ≤ κ1 * Real.sqrt (max B 0) + 1 := by positivity
    simp only [s, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg (show 0 ≤ LN N by have := one_le_LN Mo N; linarith)]
    calc |pilotRateH D N| * ((κ1 * Real.sqrt (max B 0) + 1) * LN N)
        = (κ1 * Real.sqrt (max B 0) + 1) * (|pilotRateH D N| * LN N) := by ring
      _ ≤ (κ1 * Real.sqrt (max B 0) + 1) * 1 := mul_le_mul_of_nonneg_left hN.1 ha
      _ = _ := mul_one _
  · -- (A3), bounded form
    filter_upwards [rate_small Mo one_pos, hCd] with N hN hCdN
    set cl := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc))⁻¹
    have hcl0 : 0 ≤ cl := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hNh : 0 ≤ Nh D N ^ ((d : ℝ) / 2) := Real.rpow_nonneg (Nh_pos Mo N).le _
    have e : ∑ k ∈ D.K N, cl * W N k = κ2 * LN N ^ 2 * (cl * ∑ k ∈ D.K N, Xf k ^ (-(γ i))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [W]; ring
    rw [e]
    have h1 : cl * ∑ k ∈ D.K N, Xf k ^ (-(γ i)) ≤ max Cd 0 * Nh D N ^ ((d : ℝ) / 2) :=
      hCdN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNh)
    have hmC : 0 ≤ κ2 * max Cd 0 := mul_nonneg hκ2 (le_max_right _ _)
    calc pilotRateH D N ^ 2 * (κ2 * LN N ^ 2 * (cl * ∑ k ∈ D.K N, Xf k ^ (-(γ i))))
        ≤ pilotRateH D N ^ 2 * (κ2 * LN N ^ 2 * (max Cd 0 * Nh D N ^ ((d : ℝ) / 2))) := by gcongr
      _ = κ2 * max Cd 0 * (pilotRateH D N ^ 2 * (Nh D N ^ ((d : ℝ) / 2) * LN N ^ 2)) := by ring
      _ ≤ κ2 * max Cd 0 * 1 := mul_le_mul_of_nonneg_left hN.2 hmC
      _ = _ := mul_one _

end Microergodic.C5b
