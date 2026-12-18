import Mathlib
import MLEJets.QuadCoupArith

/-!
# `prop:quad`(d): sharpness in the mean (class 2: the lower bounds of `lem:quadleak` are hypotheses)

Paper: `part1.tex`, Proposition `prop:quad`(d) and its proof.

* `centring_identity`: `E|X^T_k|² - v_k = e_k²` exactly, from `E(E_k | Y) = 0` (conditional expectation, real and
  imaginary parts: `E(Re X̄ E) = E(X_r E_r + X_i E_i) = 0`).
* `shift_eq`: with `J = 0` (`a₀ ≡ 1`, `H_N = #𝒦_N`, `μ̂_{N,0}` the average of `|X_k|²/B₀(k)`), the standardized mean
  shift `(#𝒦_N)^{1/2}(E μ̂^T_{N,0} - E μ̂_{N,0})` equals `(#𝒦_N)^{-1/2} ∑ e_k²/B₀(k)`.
* **`quad_d_iid`**, **`quad_d_strat`**: this shift tends to `+∞` for `a_iid < a` (design (I), from `e_k² ≥ c/n`) and
  `a_strat < a < 1` (design (II), from `e_k² ≥ c h^d {min(1, h²|k|²) + h^{2β-d}}`), given `B₀(k) ≤ C|k|^{-2β}`,
  `#𝒦_N ≤ C N^d` and the lattice lower bounds `∑_{𝒦_N} |k|^r ≥ c N^{r+d}`.
-/

open MeasureTheory Filter Topology Real

namespace MLEJets.Quad

/-! ### Centring -/

/-- **`E|X^T_k|² - v_k = e_k²`.** Write `X_k = X_r + i X_i` (measurable for the field σ-algebra `m_Y`) and
`E_k = E_r + i E_i` with `E(E_r | Y) = E(E_i | Y) = 0`. Then
`E|X_k + E_k|² - E|X_k|² = E|E_k|²`. -/
theorem centring_identity {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ m₀) {Xr Xi Er Ei : Ω → ℝ}
    (hXr : StronglyMeasurable[mY] Xr) (hXi : StronglyMeasurable[mY] Xi)
    (hEr : μ[Er | mY] =ᵐ[μ] 0) (hEi : μ[Ei | mY] =ᵐ[μ] 0)
    (iEr : Integrable Er μ) (iEi : Integrable Ei μ) (iXEr : Integrable (Xr * Er) μ) (iXEi : Integrable (Xi * Ei) μ)
    (iXr2 : Integrable (fun ω => Xr ω ^ 2) μ) (iXi2 : Integrable (fun ω => Xi ω ^ 2) μ)
    (iEr2 : Integrable (fun ω => Er ω ^ 2) μ) (iEi2 : Integrable (fun ω => Ei ω ^ 2) μ) :
    (∫ ω, ((Xr ω + Er ω) ^ 2 + (Xi ω + Ei ω) ^ 2) ∂μ) - ∫ ω, (Xr ω ^ 2 + Xi ω ^ 2) ∂μ =
      ∫ ω, (Er ω ^ 2 + Ei ω ^ 2) ∂μ := by
  have hcross : ∀ {X E : Ω → ℝ}, StronglyMeasurable[mY] X → μ[E | mY] =ᵐ[μ] 0 → Integrable E μ →
      Integrable (X * E) μ → ∫ ω, X ω * E ω ∂μ = 0 := by
    intro X E hX hE iE iXE
    have h1 := integral_condExp (μ := μ) (f := X * E) hmY
    have h2 := condExp_mul_of_stronglyMeasurable_left hX iXE iE
    change ∫ ω, (X * E) ω ∂μ = 0
    rw [← h1, integral_congr_ae h2]
    have : (X * μ[E | mY]) =ᵐ[μ] 0 := hE.mono fun ω hω => by simp [hω]
    rw [integral_congr_ae this]; simp
  have c1 := hcross hXr hEr iEr iXEr
  have c2 := hcross hXi hEi iEi iXEi
  have iA : Integrable (fun ω => Xr ω ^ 2 + Xi ω ^ 2) μ := iXr2.add iXi2
  have iB : Integrable (fun ω => Er ω ^ 2 + Ei ω ^ 2) μ := iEr2.add iEi2
  have iC : Integrable (fun ω => 2 * (Xr ω * Er ω) + 2 * (Xi ω * Ei ω)) μ :=
    (iXEr.const_mul 2).add (iXEi.const_mul 2)
  have iC1 : Integrable (fun ω => 2 * (Xr ω * Er ω)) μ := iXEr.const_mul 2
  have iC2 : Integrable (fun ω => 2 * (Xi ω * Ei ω)) μ := iXEi.const_mul 2
  have iAB : Integrable (fun ω => (Xr ω ^ 2 + Xi ω ^ 2) + (Er ω ^ 2 + Ei ω ^ 2)) μ := iA.add iB
  have hexp : (fun ω => (Xr ω + Er ω) ^ 2 + (Xi ω + Ei ω) ^ 2) = fun ω =>
      ((Xr ω ^ 2 + Xi ω ^ 2) + (Er ω ^ 2 + Ei ω ^ 2)) + (2 * (Xr ω * Er ω) + 2 * (Xi ω * Ei ω)) := by
    funext ω; ring
  rw [hexp, integral_add iAB iC, integral_add iA iB, integral_add iC1 iC2,
    integral_const_mul, integral_const_mul]
  rw [c1, c2]; ring

/-- With `J = 0`, `(#𝒦)^{1/2}((1/#𝒦)∑(E|X^T_k|² - v_k)/B₀(k)) = (#𝒦)^{-1/2}∑ e_k²/B₀(k)` when
`E|X^T_k|² - v_k = e_k²`. -/
theorem shift_eq {κ : Type*} (K : Finset κ) (hK : 0 < K.card) (m2T v e2 B0 : κ → ℝ)
    (hcent : ∀ k ∈ K, m2T k - v k = e2 k) :
    (K.card : ℝ) ^ (1 / 2 : ℝ) * ((1 / K.card) * ∑ k ∈ K, (m2T k - v k) / B0 k) =
      (K.card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K, e2 k / B0 k := by
  have hc : (0 : ℝ) < K.card := by exact_mod_cast hK
  rw [Finset.sum_congr rfl fun k hk => by rw [hcent k hk]]
  rw [← mul_assoc]; congr 1
  rw [rpow_neg hc.le]
  have hsq : ((K.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = K.card := by
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
  have hs : 0 < (K.card : ℝ) ^ (1 / 2 : ℝ) := rpow_pos_of_pos hc _
  generalize (K.card : ℝ) ^ (1 / 2 : ℝ) = t at hsq hs ⊢
  rw [← hsq]; field_simp

/-! ### The lower bound -/

/-- Pointwise: if `#𝒦 ≤ c_K N^d` and `g ≤ e²/B₀`, `g ≥ 0` on `𝒦`, then
`c_K^{-1/2} N^{-d/2} ∑ g ≤ (#𝒦)^{-1/2} ∑ e²/B₀`. -/
theorem shift_ge {κ : Type*} (K : Finset κ) (e2 B0 g : κ → ℝ) {N cK d : ℝ} (hN : 0 < N) (hcK : 0 < cK)
    (hc0 : 0 < K.card) (hcard : (K.card : ℝ) ≤ cK * N ^ d) (hg : ∀ k ∈ K, g k ≤ e2 k / B0 k)
    (hg0 : ∀ k ∈ K, 0 ≤ g k) :
    cK ^ (-(1 / 2 : ℝ)) * N ^ (-(d / 2)) * ∑ k ∈ K, g k ≤
      (K.card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K, e2 k / B0 k := by
  have hc : (0 : ℝ) < K.card := by exact_mod_cast hc0
  have h1 : (cK * N ^ d) ^ (-(1 / 2 : ℝ)) ≤ (K.card : ℝ) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos hc hcard (by norm_num)
  have h2 : (cK * N ^ d) ^ (-(1 / 2 : ℝ)) = cK ^ (-(1 / 2 : ℝ)) * N ^ (-(d / 2)) := by
    rw [mul_rpow hcK.le (rpow_nonneg hN.le _), ← rpow_mul hN.le]; ring_nf
  rw [← h2]
  exact mul_le_mul h1 (Finset.sum_le_sum hg) (Finset.sum_nonneg hg0) (rpow_nonneg hc.le _)

/-- `e²/B₀ ≥ (c/C) h^d |k|^{2β}` from `e² ≥ c h^d` and `0 < B₀ ≤ C|k|^{-2β}`. -/
lemma e2_div_B0_ge {e2 B0 nk c C hd β : ℝ} (hc : 0 < c) (hC : 0 < C) (hhd : 0 < hd) (hnk : 0 < nk)
    (hB0 : 0 < B0) (hB0le : B0 ≤ C * nk ^ (-(2 * β))) (he : c * hd ≤ e2) :
    c / C * hd * nk ^ (2 * β) ≤ e2 / B0 := by
  have hp : 0 < nk ^ (2 * β) := rpow_pos_of_pos hnk _
  have : c / C * hd * nk ^ (2 * β) = c * hd / (C * nk ^ (-(2 * β))) := by
    rw [rpow_neg hnk.le]; field_simp
  rw [this]
  exact div_le_div₀ (le_trans (by positivity) he) he hB0 hB0le

/-- **`prop:quad`(d), design (I).** For `a > a_iid`, `N = h^{-a}`, `1/n = h^d`: if `e_k² ≥ c h^d` on `𝒦_N`
(Lemma `lem:quadleak`(I), as `v_k → 0`), `0 < B₀(k) ≤ C|k|^{-2β}`, `0 < #𝒦_N ≤ C N^d` and
`∑_{𝒦_N}|k|^{2β} ≥ c N^{2β+d}`, then `(#𝒦_N)^{-1/2}∑ e_k²/B₀(k) → ∞`. -/
theorem quad_d_iid {ι κ : Type*} {l : Filter ι} {β d a : ℝ} (hd : 0 < d) (hβ : d < 2 * β) (ha : aIid β d < a)
    {h N : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (K : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ K i, 0 < nk k)
    (hcard : ∃ C > 0, ∀ᶠ i in l, 0 < (K i).card ∧ ((K i).card : ℝ) ≤ C * N i ^ d)
    (B0 : ι → κ → ℝ) (hB0 : ∃ C > 0, ∀ᶠ i in l, ∀ k ∈ K i, 0 < B0 i k ∧ B0 i k ≤ C * nk k ^ (-(2 * β)))
    (hsumlow : ∃ c > 0, ∀ᶠ i in l, c * N i ^ (2 * β + d) ≤ ∑ k ∈ K i, nk k ^ (2 * β))
    (e2 : ι → κ → ℝ) (he : ∃ c > 0, ∀ᶠ i in l, ∀ k ∈ K i, c * h i ^ d ≤ e2 i k) :
    Tendsto (fun i => ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2 i k / B0 i k) l atTop := by
  obtain ⟨cK, hcK, hK⟩ := hcard
  obtain ⟨CB, hCB, hB⟩ := hB0
  obtain ⟨cS, hcS, hS⟩ := hsumlow
  obtain ⟨ce, hce, hE⟩ := he
  have hpos : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hexp := iid_exponent_neg hd hβ ha
  set M := cK ^ (-(1 / 2 : ℝ)) * (ce / CB) * cS with hM
  have hM0 : 0 < M := by positivity
  have hlim : Tendsto (fun i => M * h i ^ (d - a * (2 * β + d / 2))) l atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp hh).const_mul_atTop hM0
  refine tendsto_atTop_mono' l ?_ hlim
  filter_upwards [hpos, hK, hB, hS, hE] with i hi ⟨hc0, hci⟩ hBi hSi hEi
  have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
  have hhd : 0 < h i ^ d := rpow_pos_of_pos hi _
  have hge := shift_ge (K i) (e2 i) (B0 i) (fun k => ce / CB * h i ^ d * nk k ^ (2 * β)) hN0 hcK hc0 hci
    (fun k hk => e2_div_B0_ge hce hCB hhd (hnk i k hk) (hBi k hk).1 (hBi k hk).2 (hEi k hk))
    (fun k hk => by have := hnk i k hk; positivity)
  refine le_trans ?_ hge
  rw [← Finset.mul_sum]
  have hsum := mul_le_mul_of_nonneg_left hSi (show 0 ≤ ce / CB * h i ^ d by positivity)
  calc M * h i ^ (d - a * (2 * β + d / 2))
      = cK ^ (-(1 / 2 : ℝ)) * N i ^ (-(d / 2)) * (ce / CB * h i ^ d * (cS * N i ^ (2 * β + d))) := by
        rw [hM, hN, ← rpow_mul_Npow hi]
        have : (h i ^ (-a)) ^ (-(d / 2)) * (h i ^ (-a)) ^ (2 * β + d) = (h i ^ (-a)) ^ (2 * β + d / 2) := by
          rw [← rpow_add (rpow_pos_of_pos hi _)]; ring_nf
        rw [← this]; ring
    _ ≤ cK ^ (-(1 / 2 : ℝ)) * N i ^ (-(d / 2)) * (ce / CB * h i ^ d * ∑ k ∈ K i, nk k ^ (2 * β)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **`prop:quad`(d), design (II).** For `a_strat < a < 1`, `N = h^{-a}`: if, on `𝒦_N` (`|k| ≤ N`),
`e_k² ≥ c h^d {min(1, h²|k|²) + h^{2β-d}}` (Lemma `lem:quadleak`(II), valid for `2 ≤ |k| ≤ 1/(2h)`),
`0 < B₀(k) ≤ C|k|^{-2β}`, `0 < #𝒦_N ≤ C N^d` and `∑_{𝒦_N}|k|^r ≥ c N^{r+d}` for `r = 2β, 2β+2`, then
`(#𝒦_N)^{-1/2}∑ e_k²/B₀(k) → ∞`. -/
theorem quad_d_strat {ι κ : Type*} {l : Filter ι} {β d a : ℝ} (hd : 0 < d) (hβ : d < 2 * β)
    (ha : aStrat β d < a) (ha1 : a < 1)
    {h N : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (K : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ K i, 0 < nk k) (hKN : ∀ i, ∀ k ∈ K i, nk k ≤ N i)
    (hcard : ∃ C > 0, ∀ᶠ i in l, 0 < (K i).card ∧ ((K i).card : ℝ) ≤ C * N i ^ d)
    (B0 : ι → κ → ℝ) (hB0 : ∃ C > 0, ∀ᶠ i in l, ∀ k ∈ K i, 0 < B0 i k ∧ B0 i k ≤ C * nk k ^ (-(2 * β)))
    (hsumlow : ∀ r, 0 ≤ r → ∃ c > 0, ∀ᶠ i in l, c * N i ^ (r + d) ≤ ∑ k ∈ K i, nk k ^ r)
    (e2 : ι → κ → ℝ)
    (he : ∃ c > 0, ∀ᶠ i in l, ∀ k ∈ K i,
      c * h i ^ d * (min 1 (h i ^ 2 * nk k ^ 2) + h i ^ (2 * β - d)) ≤ e2 i k) :
    Tendsto (fun i => ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2 i k / B0 i k) l atTop := by
  obtain ⟨cK, hcK, hK⟩ := hcard
  obtain ⟨CB, hCB, hB⟩ := hB0
  obtain ⟨c1, hc1, hS1⟩ := hsumlow (2 * β + 2) (by linarith)
  obtain ⟨c2, hc2, hS2⟩ := hsumlow (2 * β) (by linarith)
  obtain ⟨ce, hce, hE⟩ := he
  have hpos : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  -- `N ≤ 1/(2h)` eventually, as `a < 1`
  have hsmall : ∀ᶠ i in l, 2 * h i ^ (1 - a) ≤ 1 := by
    have := ((tendsto_rpow_nhdsGT_zero (by linarith : (0 : ℝ) < 1 - a)).comp hh).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  -- the two exponents
  set e1 := d + 2 - a * (2 * β + 2 + d / 2) with he1
  set e2' := 2 * β - a * (2 * β + d / 2) with he2'
  have hneg : e1 < 0 ∨ e2' < 0 := by
    rcases strat_exponent_neg hd hβ ha with h1 | h2
    · left; linarith
    · by_cases hs : 2 * β - d < 2
      · right; rw [d_add_sQ_of_lt hs] at h2; linarith
      · left
        have hs2 : sQ β d = 2 := by unfold sQ; rw [min_eq_right (by linarith)]
        rw [hs2] at h2
        have := aStrat_pos hd hβ
        have ha0 : 0 < a := lt_trans this ha
        nlinarith
  set M := cK ^ (-(1 / 2 : ℝ)) * (ce / CB) with hM
  have hM0 : 0 < M := by positivity
  -- pointwise lower bound `M (c1 h^{e1} + c2 h^{e2'})`
  have hlow : ∀ᶠ i in l, M * (c1 * h i ^ e1 + c2 * h i ^ e2') ≤
      ((K i).card : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ K i, e2 i k / B0 i k := by
    filter_upwards [hpos, hK, hB, hS1, hS2, hE, hsmall] with i hi ⟨hc0, hci⟩ hBi hS1i hS2i hEi hsi
    have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
    have hhd : 0 < h i ^ d := rpow_pos_of_pos hi _
    have hNh : h i * N i ≤ 1 / 2 := by
      rw [hN]
      have : h i * h i ^ (-a) = h i ^ (1 - a) := by
        rw [← rpow_one_add' hi.le (by linarith)]; ring_nf
      rw [this]; linarith
    set g : κ → ℝ := fun k => ce / CB * (h i ^ (d + 2) * nk k ^ (2 * β + 2) + h i ^ (2 * β) * nk k ^ (2 * β))
      with hg
    have hge := shift_ge (K i) (e2 i) (B0 i) g hN0 hcK hc0 hci (fun k hk => by
        have hnk' := hnk i k hk
        have hmin : min 1 (h i ^ 2 * nk k ^ 2) = h i ^ 2 * nk k ^ 2 := by
          apply min_eq_right
          have : h i * nk k ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (hKN i k hk) hi.le) hNh
          nlinarith [mul_pos hi hnk']
        have hEk := hEi k hk
        rw [hmin] at hEk
        have hX : 0 < h i ^ 2 * nk k ^ 2 + h i ^ (2 * β - d) := by positivity
        have := e2_div_B0_ge (e2 := e2 i k) (B0 := B0 i k) (hd := h i ^ d * (h i ^ 2 * nk k ^ 2 + h i ^ (2 * β - d))) hce hCB
          (by positivity) hnk' (hBi k hk).1 (hBi k hk).2 (by rw [← mul_assoc]; exact hEk)
        refine le_trans (le_of_eq ?_) this
        simp only [hg]
        rw [show h i ^ (d + 2) = h i ^ d * h i ^ 2 by rw [rpow_add hi, rpow_two],
          show nk k ^ (2 * β + 2) = nk k ^ (2 * β) * nk k ^ 2 by rw [rpow_add hnk', rpow_two],
          show h i ^ (2 * β) = h i ^ d * h i ^ (2 * β - d) by rw [← rpow_add hi]; ring_nf]
        ring)
      (fun k hk => by have := hnk i k hk; simp only [hg]; positivity)
    refine le_trans ?_ hge
    have hsum : ∑ k ∈ K i, g k = ce / CB * (h i ^ (d + 2) * ∑ k ∈ K i, nk k ^ (2 * β + 2) +
        h i ^ (2 * β) * ∑ k ∈ K i, nk k ^ (2 * β)) := by
      simp only [hg, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum]
    have hNp : ∀ x, (h i ^ (-a)) ^ x = h i ^ (-a * x) := fun x => (rpow_mul hi.le _ _).symm
    calc M * (c1 * h i ^ e1 + c2 * h i ^ e2')
        = cK ^ (-(1 / 2 : ℝ)) * N i ^ (-(d / 2)) * (ce / CB * (h i ^ (d + 2) * (c1 * N i ^ (2 * β + 2 + d)) +
            h i ^ (2 * β) * (c2 * N i ^ (2 * β + d)))) := by
          rw [hM, hN, hNp, hNp, hNp, he1, he2']
          have r1 : h i ^ (d + 2 - a * (2 * β + 2 + d / 2)) =
              h i ^ (-a * -(d / 2)) * (h i ^ (d + 2) * h i ^ (-a * (2 * β + 2 + d))) := by
            rw [← rpow_add hi, ← rpow_add hi]; ring_nf
          have r2 : h i ^ (2 * β - a * (2 * β + d / 2)) =
              h i ^ (-a * -(d / 2)) * (h i ^ (2 * β) * h i ^ (-a * (2 * β + d))) := by
            rw [← rpow_add hi, ← rpow_add hi]; ring_nf
          rw [r1, r2]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hS1i (by positivity))
            (mul_le_mul_of_nonneg_left hS2i (by positivity))
  rcases hneg with hn | hn
  · have hlim : Tendsto (fun i => M * c1 * h i ^ e1) l atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hn).comp hh).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' l ?_ hlim
    filter_upwards [hlow, hpos] with i hi hpi
    refine le_trans ?_ hi
    have : 0 ≤ c2 * h i ^ e2' := by have := rpow_pos_of_pos hpi e2'; positivity
    nlinarith
  · have hlim : Tendsto (fun i => M * c2 * h i ^ e2') l atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hn).comp hh).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' l ?_ hlim
    filter_upwards [hlow, hpos] with i hi hpi
    refine le_trans ?_ hi
    have : 0 ≤ c1 * h i ^ e1 := by have := rpow_pos_of_pos hpi e1; positivity
    nlinarith

end MLEJets.Quad
