import MLEJets.GridTaper.Companion5bFluctDischAL
import MLEJets.GridTaper.Companion5bG2
/-!
# Companion Theorem 5(b), HSs step (d): part (B), from the model alone

`H_{ik}(b) = c_ic_βB_0(k;β)·∂_βB_i(k;b)/B_0(k;b)²` (`hB_eq`, on `{b ∈ 𝓑, d < 2b}`), with derivative
`c_ic_βB_0(β)·qd1(∂B_i, ∂²B_i, B_0, ∂B_0)` bounded on the pilot window by `W_{ik} = c_ic_βκX^{-γ_i}(1+log(1+N))²`.
With `c_β²N^d ≤ 1/κ` (`diag_last_lower`): (B2) `∑_kH_{ik}(β)² ≤ s_i²`, `s_i = K(1+log(1+N))/N^{d/2}`
(`env_sq_sum_le`); (B3) `|r_N|∑_kW_{ik} ≤ t_i = K'|r_N|(1+log(1+N))²` (`det_sum_le`); the score rate
`u = 1 + |r_N|N^{d/2}(1+log(1+N))` (`scoreMu_pilot_isBigOP`), `us_i → 0` (`logN_div_tendsto`, `rate_log2_tendsto`),
`ut_i = O(1)` (`rate_log3_le`).

* **`flucB_littleOP_model`**: part (B) is `o_P(1)`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

lemma hB_eq (N : ℕ) (i : Fin (J + 1)) (k : Fin d → ℤ) (b : ℝ) (hdB : dBh D bβ N b i k = Bit D bβ N 1 i k b) :
    hB D bβ μ β N i k b = (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc))⁻¹ *
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        (Bh D bβ N β 0 k * (Bit D bβ N 1 i k b / Bit D bβ N 0 0 k b ^ 2)) := by
  simp only [hB, nuK, hdB, ← Bh_eq_Bit]
  by_cases h : Bh D bβ N b 0 k = 0
  · simp [h]
  · congr 1; field_simp

lemma pilotRateH_pos_ev (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    ∀ᶠ N in atTop, 0 < pilotRateH D N := by
  filter_upwards [Mo.design.h_tendsto.eventually (Iio_mem_nhds one_pos)] with N hN
  have hh := Mo.design.h_pos N
  have : 0 < Real.log (1 / D.h N) := Real.log_pos ((one_lt_div hh).2 hN)
  unfold pilotRateH
  exact mul_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos this _)

/-- `c_β²N^d ≤ 1/κ` and `c_βN^{d/2} ≤ √(1/κ)` eventually. -/
lemma cB_bound (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ κ > 0, ∀ᶠ N in atTop,
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 * Nh D N ^ d ≤ 1 / κ ∧
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ * Nh D N ^ ((d : ℝ) / 2) ≤
        Real.sqrt (1 / κ) := by
  obtain ⟨κ, hκ, hev⟩ := diag_last_lower (μ := μ) R Mo A
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, (aE_diag_tendsto R Mo A (Fin.last (J + 1))).eventually_gt_atTop 0] with N hN hD
  set Dl := gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))
  set cb := (Real.sqrt Dl)⁻¹
  have hcb : cb ^ 2 * Dl = 1 := by simp only [cb, inv_pow, Real.sq_sqrt hD.le]; field_simp
  have hcb0 : 0 ≤ cb := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hNh := Nh_pos Mo N
  have h1 : cb ^ 2 * Nh D N ^ d ≤ 1 / κ := by
    rw [le_div_iff₀ hκ]
    calc cb ^ 2 * Nh D N ^ d * κ = cb ^ 2 * (κ * Nh D N ^ d) := by ring
      _ ≤ cb ^ 2 * Dl := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
      _ = 1 := hcb
  refine ⟨h1, ?_⟩
  have e : (cb * Nh D N ^ ((d : ℝ) / 2)) ^ 2 = cb ^ 2 * Nh D N ^ d := by
    rw [mul_pow, show (Nh D N ^ ((d : ℝ) / 2)) ^ 2 = Nh D N ^ d from by
      rw [← Real.rpow_mul_natCast hNh.le, ← Real.rpow_natCast]; congr 1; push_cast; ring]
  calc cb * Nh D N ^ ((d : ℝ) / 2) = Real.sqrt ((cb * Nh D N ^ ((d : ℝ) / 2)) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hcb0 (Real.rpow_nonneg hNh.le _))).symm
    _ ≤ Real.sqrt (1 / κ) := Real.sqrt_le_sqrt (e ▸ h1)

/-- **Part (B) of step (d) is `o_P(1)`, from the model alone.** -/
theorem flucB_littleOP_model (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    IsLittleOP P atTop (fun N ω =>
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
          muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m) 1 := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hγ0 : γ 0 = 0 := Mo.gamma_zero
  obtain ⟨C, c, hC, hc, hE⟩ := env_window Mo A
  obtain ⟨κd, hκd, hcB⟩ := cB_bound (μ := μ) R Mo A
  obtain ⟨Br, hBr⟩ := rate_log3_le Mo
  choose Bs hBs using fun i => env_sq_sum_le (μ := μ) R Mo A le_rfl i
  choose Cd hCd using fun i => det_sum_le (μ := μ) R Mo A i
  set Xf : (Fin d → ℤ) → ℝ := fun k => 1 + ‖freqPt D.L k‖
  set LN : ℕ → ℝ := fun N => 1 + Real.log (1 + Nh D N)
  have hLN1 : ∀ N, 1 ≤ LN N := one_le_LN Mo
  set ν : ℕ → ℝ := fun N => Nh D N ^ ((d : ℝ) / 2)
  have hν : ∀ N, 0 < ν N := fun N => Real.rpow_pos_of_pos (Nh_pos Mo N) _
  have hν2 : ∀ N, ν N ^ 2 = Nh D N ^ d := fun N => by
    simp only [ν]; rw [← Real.rpow_mul_natCast (Nh_pos Mo N).le, ← Real.rpow_natCast]; congr 1; push_cast; ring
  set cI : ℕ → Fin (J + 1) → ℝ := fun N i => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc))⁻¹
  set cB : ℕ → ℝ := fun N => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹
  have hcI0 : ∀ N i, 0 ≤ cI N i := fun N i => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hcB0 : ∀ N, 0 ≤ cB N := fun N => inv_nonneg.2 (Real.sqrt_nonneg _)
  set κ0 := C ^ 2 / c ^ 2
  set κ1 := C ^ 2 / c ^ 2 * (1 + 2 * (C / c) + 0 * (C / c) ^ 2)
  have hκ0 : 0 ≤ κ0 := by positivity
  have hκ1 : 0 ≤ κ1 := by positivity
  set ι := Real.sqrt (1 / κd)
  have hι : 0 ≤ ι := Real.sqrt_nonneg _
  set H1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ → ℝ := fun i N k x => cI N i * cB N *
    (Bh D bβ N β 0 k * qd1 (Bit D bβ N 1 i k) (Bit D bβ N 2 i k) (Bit D bβ N 0 0 k) (Bit D bβ N 1 0 k) x)
  set W : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun i N k =>
    cI N i * cB N * (κ1 * Xf k ^ (-(γ i)) * LN N ^ 2)
  set Ks : Fin (J + 1) → ℝ := fun i => κ0 * Real.sqrt (max (Bs i) 0 / κd) + 1
  set s : Fin (J + 1) → ℕ → ℝ := fun i N => Ks i * LN N / ν N
  set Kt : Fin (J + 1) → ℝ := fun i => κ1 * max (Cd i) 0 * ι + 1
  set t : Fin (J + 1) → ℕ → ℝ := fun i N => Kt i * (|pilotRateH D N| * LN N ^ 2)
  have hKs : ∀ i, 0 ≤ Ks i := fun i => by simp only [Ks]; positivity
  have hKt : ∀ i, 0 < Kt i := fun i => by
    have := le_max_right (Cd i) 0; simp only [Kt]; positivity
  -- pointwise facts on the window
  have hpt : ∀ i, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (hB D bβ μ β N i k) (H1 i N k x) x ∧ |H1 i N k x| ≤ W i N k ∧
      |hB D bβ μ β N i k x| ≤ cI N i * cB N * (κ0 * Xf k ^ (-(γ i)) * LN N) := by
    intro i
    filter_upwards [hE] with N hN k hk x hx
    obtain ⟨hxI, hxd, hB', hlow⟩ := hN k hk x hx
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
    have hG0 : c * p ≤ Bit D bβ N 0 0 k x := by rw [← Bh_eq_Bit]; exact hlow
    have hGpos : 0 < Bit D bβ N 0 0 k x := (mul_pos hc hp).trans_le hG0
    have hd := fun r (hr : r ≤ 2) j => hasDerivAt_Bit (D := D) A hγ hxI hxd N r hr j k
    have hFb : ∀ r, r ≤ 3 → |Bit D bβ N r i k x| ≤ (C * (p * q)) * Lk ^ r := fun r hr => by
      have := hB' i r hr; rw [rpow_split hX0] at this; simpa only [mul_assoc] using this
    have hGb : ∀ r, r ≤ 3 → |Bit D bβ N r 0 k x| ≤ (C * p) * Lk ^ r := fun r hr => by
      have := hB' 0 r hr; rw [hγ0, add_zero] at this; exact this
    have hK : |Bh D bβ N β 0 k| ≤ C * p := by
      have := hBβ 0 0 (by norm_num); rw [hγ0, add_zero, pow_zero, mul_one, ← Bh_eq_Bit] at this; exact this
    have hK0 : 0 ≤ Bh D bβ N β 0 k := (Bh0_pos_of_mem Mo A hγ A.mem (by linarith [Mo.two_beta]) N k).le
    have hKa : Bh D bβ N β 0 k ≤ C * p := (le_abs_self _).trans hK
    have hF1 : |Bit D bβ N 1 i k x| ≤ C * (p * (q * Lk)) := by
      have := hFb 1 (by norm_num); rw [pow_one] at this; linarith [show C * (p * q) * Lk = C * (p * (q * Lk)) by ring]
    have hF2 : |Bit D bβ N 2 i k x| ≤ C * (p * (q * Lk)) * Lk := by
      have := hFb 2 (by norm_num); linarith [show C * (p * q) * Lk ^ 2 = C * (p * (q * Lk)) * Lk by ring]
    have hQ := abs_qd1_le (F := Bit D bβ N 1 i k) (F1 := Bit D bβ N 2 i k) (G := Bit D bβ N 0 0 k)
      (G1 := Bit D bβ N 1 0 k) (mul_pos hc hp) hG0 hF1 hF2 (by simpa using hGb 1 (by norm_num))
    have hcc : 0 ≤ cI N i * cB N := mul_nonneg (hcI0 N i) (hcB0 N)
    refine ⟨?_, ?_, ?_⟩
    · have h := ((hasDerivAt_div_sq (hd 1 (by norm_num) i) (hd 0 (by norm_num) 0) hGpos.ne').const_mul
        (Bh D bβ N β 0 k)).const_mul (cI N i * cB N)
      have hU : IsOpen (Ioo lo hi ∩ {b : ℝ | (d : ℝ) < 2 * b}) :=
        isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds ⟨hxI, hxd⟩] with b hb
      exact hB_eq N i k b (dBh_eq_Bit A hγ hb.1 hb.2 N i k)
    · simp only [H1, W, abs_mul, abs_of_nonneg (hcI0 N i), abs_of_nonneg (hcB0 N), abs_of_nonneg hK0]
      refine mul_le_mul_of_nonneg_left ?_ hcc
      calc Bh D bβ N β 0 k * |qd1 (Bit D bβ N 1 i k) (Bit D bβ N 2 i k) (Bit D bβ N 0 0 k) (Bit D bβ N 1 0 k) x|
          ≤ C * p * (C * (p * (q * Lk)) / (c * p) ^ 2 * (1 + 2 * (C * p) / (c * p)) * Lk) :=
            mul_le_mul hKa hQ (abs_nonneg _) (by positivity)
        _ = C * p * (C * (p * (q * Lk)) / (c * p) ^ 2 *
              (1 + 2 * (C * p) / (c * p) + 0 * (C * p) ^ 2 / (c * p) ^ 2)) * Lk := by ring
        _ = κ1 * (q * Lk) * Lk := by rw [env_alg hc hp]
        _ ≤ κ1 * (q * LN N) * LN N := mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLN hq.le) hκ1) hLN (by linarith)
            (mul_nonneg hκ1 (mul_nonneg hq.le (by linarith [hLN1 N])))
        _ = κ1 * q * LN N ^ 2 := by ring
    · rw [hB_eq N i k x (dBh_eq_Bit A hγ hxI hxd N i k), abs_mul, abs_of_nonneg hcc]
      refine mul_le_mul_of_nonneg_left ?_ hcc
      rw [abs_mul, abs_of_nonneg hK0]
      have h2 := abs_div_pow_le 2 (mul_pos hc hp) hG0 hF1
      calc Bh D bβ N β 0 k * |Bit D bβ N 1 i k x / Bit D bβ N 0 0 k x ^ 2|
          ≤ C * p * (C * (p * (q * Lk)) / (c * p) ^ 2) := mul_le_mul hKa h2 (abs_nonneg _) (by positivity)
        _ = κ0 * q * Lk := by simp only [κ0]; field_simp
        _ ≤ κ0 * q * LN N := mul_le_mul_of_nonneg_left hLN (mul_nonneg hκ0 hq.le)
  refine flucB_littleOP_ev R Mo A ξ hξ βt hβ (scoreMu_pilot_isBigOP R Mo A ξ hξ βt hβ) H1 W s t
    (fun i => (hpt i).mono fun N h k hk x hx => (h k hk x hx).1)
    (fun i => (hpt i).mono fun N h k hk x hx => (h k hk x hx).2.1)
    (fun i N k _ => by have := hLN1 N; have := hcI0 N i; have := hcB0 N; simp only [W]; positivity)
    (fun i => Eventually.of_forall fun N => by
      have := hLN1 N; have := hν N; have : 0 < Ks i := by simp only [Ks]; positivity
      simp only [s]; positivity) ?_ ?_
    (fun i => (pilotRateH_pos_ev Mo).mono fun N hN => by
      have := hLN1 N; have := hKt i; have : 0 < |pilotRateH D N| := abs_pos.2 hN.ne'
      simp only [t]; positivity) ?_ ?_
  · -- (B2)
    intro i
    filter_upwards [hpt i, hcB, hBs i, (aE_diag_tendsto R Mo A i.castSucc).eventually_gt_atTop 0]
      with N h hcBN hBN hD
    have hcl : cI N i ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc = 1 := by
      simp only [cI, inv_pow, Real.sq_sqrt hD.le]; field_simp
    have hS : cI N i ^ 2 * ∑ k ∈ D.K N, (Xf k ^ (-(γ i))) ^ 2 ≤ max (Bs i) 0 := by
      have h0 := hBN
      rw [mul_zero, Real.rpow_zero, mul_one] at h0
      simp only [add_zero] at h0
      calc cI N i ^ 2 * ∑ k ∈ D.K N, (Xf k ^ (-(γ i))) ^ 2
          ≤ cI N i ^ 2 * (max (Bs i) 0 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) :=
            mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le))
              (sq_nonneg _)
        _ = max (Bs i) 0 * (cI N i ^ 2 * gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) := by ring
        _ = max (Bs i) 0 := by rw [hcl, mul_one]
    have hm0 : 0 ≤ max (Bs i) 0 := le_max_right _ _
    have hLN0 : 0 ≤ LN N := by linarith [hLN1 N]
    calc ∑ k ∈ D.K N, hB D bβ μ β N i k β ^ 2
        ≤ ∑ k ∈ D.K N, (cI N i * cB N * (κ0 * Xf k ^ (-(γ i)) * LN N)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((h k hk β (by simp)).2.2) 2
      _ = κ0 ^ 2 * LN N ^ 2 * (cB N ^ 2 * Nh D N ^ d) / ν N ^ 2 *
            (cI N i ^ 2 * ∑ k ∈ D.K N, (Xf k ^ (-(γ i))) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← hν2 N]
          refine Finset.sum_congr rfl fun k _ => ?_
          have := (hν N).ne'
          field_simp
      _ ≤ κ0 ^ 2 * LN N ^ 2 * (1 / κd) / ν N ^ 2 * max (Bs i) 0 := by
          gcongr
          · exact hcBN.1
      _ = (κ0 * Real.sqrt (max (Bs i) 0 / κd)) ^ 2 * (LN N / ν N) ^ 2 := by
          rw [mul_pow κ0, Real.sq_sqrt (div_nonneg hm0 hκd.le)]; ring
      _ ≤ s i N ^ 2 := by
          simp only [s]
          rw [mul_div_assoc, mul_pow (Ks i)]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
          simp only [Ks]; linarith
  · -- `u s_i → 0`
    intro i
    have h := ((logN_div_tendsto Mo).add (rate_log2_tendsto Mo)).const_mul (Ks i)
    rw [add_zero, mul_zero] at h
    refine h.congr fun N => ?_
    have hne : Nh D N ^ ((d : ℝ) / 2) ≠ 0 := (hν N).ne'
    simp only [s, LN, ν]
    field_simp
  · -- (B3)
    intro i
    filter_upwards [hcB, hCd i] with N hcBN hCdN
    have hLN0 : 0 ≤ LN N := by linarith [hLN1 N]
    have e : ∑ k ∈ D.K N, W i N k =
        κ1 * LN N ^ 2 * (cB N * ν N) * ((cI N i * ∑ k ∈ D.K N, Xf k ^ (-(γ i))) / ν N) := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hν N).ne'
      simp only [W]; field_simp
    have h1 : (cI N i * ∑ k ∈ D.K N, Xf k ^ (-(γ i))) / ν N ≤ max (Cd i) 0 := by
      rw [div_le_iff₀ (hν N)]
      exact hCdN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν N).le)
    have h0 : 0 ≤ (cI N i * ∑ k ∈ D.K N, Xf k ^ (-(γ i))) / ν N :=
      div_nonneg (mul_nonneg (hcI0 N i) (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by
        simp only [Xf]; linarith [norm_nonneg (freqPt D.L k)]) _)) (hν N).le
    rw [e]
    calc |pilotRateH D N| * (κ1 * LN N ^ 2 * (cB N * ν N) * ((cI N i * ∑ k ∈ D.K N, Xf k ^ (-(γ i))) / ν N))
        ≤ |pilotRateH D N| * (κ1 * LN N ^ 2 * ι * max (Cd i) 0) := by
          gcongr
          all_goals first | exact hcBN.2 | exact h1 | exact h0 |
            exact mul_nonneg (mul_nonneg hκ1 (sq_nonneg _)) (mul_nonneg (hcB0 N) (hν N).le)
      _ ≤ t i N := by
          simp only [t, Kt]
          have : 0 ≤ |pilotRateH D N| * LN N ^ 2 := by positivity
          nlinarith
  · -- `u t_i = O(1)`
    intro i
    refine Asymptotics.IsBigO.of_bound (Kt i * (1 + max Br 0)) ?_
    filter_upwards [(rate_log2_tendsto Mo).eventually (Iic_mem_nhds one_pos), hBr] with N hN hBrN
    have hN' : |pilotRateH D N| * LN N ^ 2 ≤ 1 := hN
    have hLN0 : 0 ≤ LN N := by linarith [hLN1 N]
    have hν1 : ν N ≤ (1 + Nh D N) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (Nh_pos Mo N).le (by linarith) (by positivity)
    have h3 : pilotRateH D N ^ 2 * ν N * LN N ^ 3 ≤ max Br 0 := by
      refine le_trans ?_ (hBrN.trans (le_max_left _ _))
      have : 0 ≤ pilotRateH D N ^ 2 * LN N ^ 3 := by positivity
      calc pilotRateH D N ^ 2 * ν N * LN N ^ 3 = pilotRateH D N ^ 2 * LN N ^ 3 * ν N := by ring
        _ ≤ pilotRateH D N ^ 2 * LN N ^ 3 * (1 + Nh D N) ^ ((d : ℝ) / 2) := mul_le_mul_of_nonneg_left hν1 this
        _ = _ := by simp only [LN]; ring
    have hu0 : 0 ≤ 1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N))) := by
      have := hν N; have := hLN1 N; simp only [ν, LN] at *; positivity
    have ht0 : 0 ≤ t i N := by have := hKt i; simp only [t]; positivity
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0,
      abs_of_nonneg ht0]
    have e : (1 + |pilotRateH D N| * (Nh D N ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)))) * t i N =
        Kt i * (|pilotRateH D N| * LN N ^ 2 + pilotRateH D N ^ 2 * ν N * LN N ^ 3) := by
      simp only [t, ν, LN]; rw [← sq_abs (pilotRateH D N)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add hN' h3) (hKt i).le

end Microergodic.C5b
