import MLEJets.Bridge.PdWeights_56f
import MLEJets.Constr2Concrete

/-!
# `gd-lem:close` at the band `|k| ≤ MN_n` under `ass:nlequi`

* `band_56f`: `MN_n ≤ r_n^{-1+a}` eventually and `r_nMN_n → 0` (`N_n = n^{1/s}`, `a = 2d/(m+1+d) < 1 - d/s`).
* **`close_taper_56f`**: for the weights on `K₁` and a taper `χ` supported in a cube and in `K₁`: for every `ε > 0`, eventually, for all
  finite sets of lattice points `|k| ≤ MN_n`: `‖∑c_k(p_k-q_k)/‖q_k‖‖ ≤ ε|c|`, `p_k ≠ 0`, and the bounds (a) of `gd-lem:close`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set Metric Module GaussianLean GaussianLean.Taper GaussianLean.WeightedL2
open scoped ENNReal

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The band.** -/
theorem band_56f {s : ℝ} {D : Set E} {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) (hd : 1 ≤ d) (hs : (d : ℝ) < s) {M : ℝ} (hM : 0 < M) :
    (∀ᶠ n in atTop, M * (Kn n : ℝ) ^ s⁻¹ ≤ rr n ^ (-1 + closeExp d m)) ∧
      Tendsto (fun n => M * (Kn n : ℝ) ^ s⁻¹ * rr n) atTop (𝓝 0) ∧ ∀ A : ℝ, ∀ᶠ n in atTop, A ≤ M * (Kn n : ℝ) ^ s⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := hd0.trans hs
  have hKr : Tendsto (fun n => (Kn n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKn
  set a := closeExp d m with ha
  have ha0 : 0 < a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 - d / s := h.deg3
  have hds : 0 < (d : ℝ) / s := by positivity
  have h1a : 0 < 1 - a := by linarith
  have hgap : 0 < (1 - a) / d - s⁻¹ := by
    rw [sub_pos, lt_div_iff₀ hd0, inv_mul_eq_div]; linarith
  set κ := ((1 - a) / d - s⁻¹) / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set δ := κ / (1 - a) with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : (-(1 / (d : ℝ)) + δ) * (-1 + a) = s⁻¹ + κ := by
    have : δ * (1 - a) = κ := by simp only [δ]; field_simp
    have e : (-(1 / (d : ℝ)) + δ) * (-1 + a) = (1 - a) / d - δ * (1 - a) := by ring
    rw [e, this]; simp only [κ]; ring
  have hMκ : ∀ᶠ n in atTop, M ≤ (Kn n : ℝ) ^ κ := ((tendsto_rpow_atTop hκ0).comp hKr).eventually_ge_atTop M
  have h1 : ∀ᶠ n in atTop, M * (Kn n : ℝ) ^ s⁻¹ ≤ rr n ^ (-1 + a) := by
    filter_upwards [h.r_pos, h.r_rate δ hδ0, hMκ, hKr.eventually_gt_atTop 0] with n hr hrr hMn hn
    calc M * (Kn n : ℝ) ^ s⁻¹ ≤ (Kn n : ℝ) ^ κ * (Kn n : ℝ) ^ s⁻¹ := by gcongr
      _ = ((Kn n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ^ (-1 + a) := by
          rw [← Real.rpow_mul hn.le, hexp, ← Real.rpow_add hn, add_comm]
      _ ≤ rr n ^ (-1 + a) := Real.rpow_le_rpow_of_nonpos hr hrr (by linarith)
  refine ⟨h1, ?_, fun A => (((tendsto_rpow_atTop (inv_pos.2 hs0)).comp hKr).const_mul_atTop hM).eventually_ge_atTop A⟩
  have h2 : Tendsto (fun n => rr n ^ a) atTop (𝓝 0) := by
    have := h.r_lim.rpow_const (Or.inr ha0.le) (p := a)
    rwa [Real.zero_rpow ha0.ne'] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [h.r_pos] with n hr; positivity
  · filter_upwards [h1, h.r_pos] with n hn hr
    calc M * (Kn n : ℝ) ^ s⁻¹ * rr n ≤ rr n ^ (-1 + a) * rr n := by gcongr
      _ = rr n ^ a := by
          nth_rewrite 2 [← Real.rpow_one (rr n)]
          rw [← Real.rpow_add hr]; congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **`gd-lem:close` for the test vectors of one cube.** -/
theorem close_taper_56f {s : ℝ} {D : Set E} {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) (hd : 1 ≤ d) (hs : (d : ℝ) < s) {K₁ : Set E}
    (hK₁ : IsCompact K₁) (hKD : K₁ ⊆ interior D) {f : E → ℝ} (hfm : Measurable f) (hfi : Integrable f) {cf Cf : ℝ} (hcf : 0 < cf) (hCf : 0 < Cf)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hfup : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-s))
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (hsupp : Function.support χ ⊆ cube a0 L) (hχK : ∀ x, x ∉ K₁ → χ x = 0) {q : ℕ} (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b)
    (hγd : ∀ b, 2 * γ b ≤ d) {M : ℝ} (hM : 0 < M) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ S : Finset (Fin d → ℤ), (∀ k ∈ S, ‖lat L k‖ ≤ M * (Kn n : ℝ) ^ s⁻¹) →
      (∀ c : (Fin d → ℤ) → ℂ, ‖∑ i : ↥S, c i.1 • (((‖qVec f χ (lat L i.1)‖ : ℂ))⁻¹ •
          (pVec f χ (x n) (uw_56f m K₁ (x n) (rr n)) (lat L i.1) - qVec f χ (lat L i.1)))‖ ≤ ε * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2)) ∧
      ∀ k ∈ S, (∫⁻ ω, ENNReal.ofReal (f ω) * ‖lprM (x n) (uw_56f m K₁ (x n) (rr n)) (modul (lat L k) (cplx χ)) ω -
              angFT (cplx χ) (ω - lat L k)‖ₑ ^ 2 ≤
            ENNReal.ofReal ((ε * (eLpNorm (fun ω => angFT (cplx χ) (ω - lat L k)) 2 (wμ volume f)).toReal) ^ 2)) ∧
          ∀ b, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ b)) * f ω) *
              ‖lprM (x n) (uw_56f m K₁ (x n) (rr n)) (modul (lat L k) (cplx χ)) ω - angFT (cplx χ) (ω - lat L k)‖ₑ ^ 2 ≤
            ENNReal.ofReal (ε ^ 2 * (1 + ‖lat L k‖) ^ (-(2 * γ b)) * f (lat L k)) := by
  intro ε hε
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set β := s / 2 with hβd
  have h2β : 2 * β = s := by simp only [β]; ring
  rw [← h2β] at hflo hfup
  have hβ : (d : ℝ) < 2 * β := by rw [h2β]; exact hs
  have hβ0 : 0 < β := by linarith
  have hβm : 2 * β < 2 * (m : ℝ) + 2 + d := by rw [h2β]; exact h.deg2
  have hmd : d ≤ m := (le_max_left _ _).trans h.deg1
  have hf : DensityRatio f (Cf / cf) (2 * β) := densityRatio_of_power hcf hβ0.le hfm hflo hfup
  obtain ⟨CW, κ', Cu, hκ', hCu, hCW, hwt⟩ := weights_lpr_56f h hKn hK₁ hKD
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := C') hd hmd hβ0
  have hhW : Tendsto rr atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h.r_lim, h.r_pos⟩
  have hlim' := (hlim.comp hhW).eventually (ge_mem_nhds (show (0 : ℝ) < min (ε ^ 2) (ε ^ 2 * cq) from lt_min (by positivity) (by positivity)))
  filter_upwards [hwt, hhW.eventually hev1, hlim', (band_56f h hKn hd hs hM).1, h.r_pos] with n hw hn hεn hband hr S hS
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  set K := rr n ^ (-1 + closeExp d m) with hK
  set lam := Real.log (1 / rr n)
  set e := closeEpsSq d C' β (rr n) K lam m with he
  have hee : e ≤ min (ε ^ 2) (ε ^ 2 * cq) := hεn
  have he1 : e ≤ ε ^ 2 := hee.trans (min_le_left _ _)
  have he2 : e ≤ ε ^ 2 * cq := hee.trans (min_le_right _ _)
  obtain ⟨Ha, -, Hb⟩ := HC (x n) (uw_56f m K₁ (x n) (rr n)) K₁ (rr n) (κ' / Kn n) hw.1 hχK hK1 hlam2 hlamKh hfm hflo hfup
  have hS' : ∀ k ∈ S, ‖lat L k‖ ≤ K := fun k hk => (hS k hk).trans hband
  constructor
  · intro c
    have := norm_sum_pVec_sub_qVec_le hw.1 hf hfi hχ hχK L S hε.le (fun c => (Hb S hS' c).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right he1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))) c
    rwa [← Finset.sum_coe_sort S] at this
  intro k hk
  have hkK := hS' k hk
  have hfk : 0 ≤ f (lat L k) := (hf.pos _).le
  refine ⟨?_, fun b => ?_⟩
  · have H0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) (lat L k) hkK
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf hfi hχ]
    calc e * f (lat L k) ≤ ε ^ 2 * cq * f (lat L k) := mul_le_mul_of_nonneg_right he2 hfk
      _ = ε ^ 2 * (cq * f (lat L k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Hq _) (by positivity)
  · have Hγ := Ha (γ b) (hγ b) (hγd b) (lat L k) hkK
    simp only [angFT_modul] at Hγ
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (ε ^ 2)]
    exact mul_le_mul_of_nonneg_right he1 (by positivity)

end MLEJets.DensityR56f
