import MLEJets.GridTaper.Companion5bOracleE
/-!
# Companion Theorem 5(b): the Lindeberg bound on the smoothness regressor (`LamRegInputs.lam_small`)

`lam_small_of`: `|λ^h_N(k)| ≤ A_N` on `𝒦_N` with `A_N/D^{e 1/2}_{N,ββ} → 0`.
Proof: `λ^h_N(k) = μ_0Φ_β(hk) + r^h_k` (`aE_last_sub`), `|Φ_β(u)| ≤ C|u|^{-d/4}` (`PhiB_bound`), `|hk| ≥ K₀h`,
`|r^h_k| ≤ C(1 + log(1/h))` (`GM.lamErr_log`), so `A_N ≤ a₁h^{-d/4} + a₂(1 + log(1/h))`, while
`D^e_{N,ββ} ≥ κh^{-d}` eventually (conclusion (2), `thm5b'_diag`); and `h^{d/2} + h^d(1+log(1/h))² → 0`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology NNReal

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

set_option maxHeartbeats 1000000 in
/-- **`LamRegInputs.lam_small`** from the hypotheses of `Thm5b'`. -/
theorem lam_small_of (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ A' : ℕ → ℝ, (∀ N, ∀ k ∈ D.K N, |aE D bβ N μ β k (Fin.last _)| ≤ A' N) ∧
      Tendsto (fun N => A' N / Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) atTop (𝓝 0) := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have hℓ := A.ell_continuousOn 0
  obtain ⟨CΦ, hCΦ0, hΦ⟩ := GcHyp'.PhiB_bound H hℓ
  obtain ⟨Cl, hl⟩ := GM.lamErr_log Mo A R
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hL : 0 < D.L := Mo.design.L_pos
  have hK0 : 0 < D.K₀ := Mo.design.K0_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hh0 : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall hh⟩
  set a1 : ℝ := |μ 0| * CΦ * D.K₀ ^ (-((d : ℝ) / 4))
  set a2 : ℝ := |Cl|
  set B : ℕ → ℝ := fun N => a1 * D.h N ^ (-((d : ℝ) / 4)) + a2 * (1 + Real.log (1 / D.h N))
  set A' : ℕ → ℝ := fun N => (((D.K N).sup fun k => ‖aE D bβ N μ β k (Fin.last _)‖₊ : ℝ≥0) : ℝ)
  -- the bound on each regressor value
  have hkB : ∀ᶠ N in atTop, ∀ k ∈ D.K N, |aE D bβ N μ β k (Fin.last _)| ≤ B N := by
    filter_upwards [hl, Mo.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN hN1 k hk
    have hk0 : 0 < ‖freqPt D.L k‖ := Mo.norm_freq_pos hk
    have hkK : D.K₀ ≤ ‖freqPt D.L k‖ := ((mem_freqSet hL).1 hk).2.1
    have hku : ‖freqPt D.L k‖ ≤ D.c * π / D.h N := Mo.norm_freq_le hk
    have hnorm : ‖D.h N • freqPt D.L k‖ = D.h N * ‖freqPt D.L k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hh N).le]
    have hpunc : D.h N • freqPt D.L k ∈ puncBall d (D.c * π) := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, hnorm]
        have := mul_le_mul_of_nonneg_left hku (hh N).le
        rwa [mul_div_cancel₀ _ (hh N).ne'] at this
      · intro h0
        have : ‖D.h N • freqPt D.L k‖ = 0 := by simp only [Set.mem_singleton_iff] at h0; rw [h0, norm_zero]
        rw [hnorm] at this
        exact (mul_pos (hh N) hk0).ne' this
    have e := aE_last_sub (μ := μ) (eβ := eβ) (ℓ := ℓ) (bβ := bβ) (β := β) N k (hh N) hc hk0
    have hsplit : aE D bβ N μ β k (Fin.last _) =
        μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k) + lamErr D bβ eβ ℓ μ β N k := by
      rw [lamErr, ← e]; ring
    have h1 : |μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k)| ≤ a1 * D.h N ^ (-((d : ℝ) / 4)) := by
      rw [abs_mul]
      have hp := hΦ _ hpunc
      have hpow : ‖D.h N • freqPt D.L k‖ ^ (-((d : ℝ) / 4)) ≤ (D.h N * D.K₀) ^ (-((d : ℝ) / 4)) := by
        rw [hnorm]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos (hh N) hK0) (mul_le_mul_of_nonneg_left hkK (hh N).le)
          (by linarith)
      rw [Real.mul_rpow (hh N).le hK0.le] at hpow
      calc |μ 0| * |PhiB (eβ β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k)|
          ≤ |μ 0| * (CΦ * (D.h N ^ (-((d : ℝ) / 4)) * D.K₀ ^ (-((d : ℝ) / 4)))) :=
            mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hpow hCΦ0)) (abs_nonneg _)
        _ = a1 * D.h N ^ (-((d : ℝ) / 4)) := by simp only [a1]; ring
    have hlog0 : 0 ≤ 1 + Real.log (1 / D.h N) := by
      have : 0 ≤ Real.log (1 / D.h N) := Real.log_nonneg (one_le_one_div (hh N) hN1)
      linarith
    have h2 : |lamErr D bβ eβ ℓ μ β N k| ≤ a2 * (1 + Real.log (1 / D.h N)) :=
      (hN k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog0)
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hAB : ∀ᶠ N in atTop, A' N ≤ |B N| := by
    filter_upwards [hkB] with N hN
    have : (D.K N).sup (fun k => ‖aE D bβ N μ β k (Fin.last _)‖₊) ≤ (|B N|).toNNReal := by
      refine Finset.sup_le fun k hk => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (abs_nonneg _), Real.norm_eq_abs]
      exact (hN k hk).trans (le_abs_self _)
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (abs_nonneg _)] at h'
  refine ⟨A', fun N k hk => ?_, ?_⟩
  · have h1 := NNReal.coe_le_coe.2 (Finset.le_sup (f := fun k => ‖aE D bβ N μ β k (Fin.last _)‖₊) hk)
    rw [coe_nnNorm, Real.norm_eq_abs] at h1
    exact h1
  -- the lower bound on `D^e_{N,ββ}`
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h := integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    have h' : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 := h
    rw [e] at h'; exact h'
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  set κ : ℝ := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  have hden : ∀ N, μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I = κ * D.h N ^ (-(d : ℝ)) := by
    intro N
    rw [Real.rpow_neg (hh N).le, Real.rpow_natCast, div_mul_eq_div_div, div_pow]
    simp only [κ]; field_simp
  have hDlow : ∀ᶠ N in atTop, κ / 2 * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    filter_upwards [(thm5b'_diag R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with N hN
    rw [hden N] at hN
    have hpos : 0 < κ * D.h N ^ (-(d : ℝ)) := mul_pos hκ (Real.rpow_pos_of_pos (hh N) _)
    rw [lt_div_iff₀ hpos] at hN
    linarith
  -- the squeeze
  set F : ℕ → ℝ := fun N => 4 / κ * (a1 ^ 2 * D.h N ^ ((d : ℝ) / 2) +
    a2 ^ 2 * (D.h N ^ (d : ℝ) * (1 + Real.log (1 / D.h N)) ^ 2))
  have hF : Tendsto F atTop (𝓝 0) := by
    have t1 : Tendsto (fun N => D.h N ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at this
      exact this.comp (tendsto_nhdsWithin_iff.1 hh0).1
    have t2 := (tendsto_rpow_mul_one_add_log_sq hd).comp hh0
    have := ((t1.const_mul (a1 ^ 2)).add (t2.const_mul (a2 ^ 2))).const_mul (4 / κ)
    simpa [F] using this
  have hq2 : Tendsto (fun N => (A' N / Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hAB, hDlow] with N hA hD
    set Dn := gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)
    have hhN := hh N
    have hp : 0 < D.h N ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hhN _
    have hDpos : 0 < Dn := lt_of_lt_of_le (by positivity) hD
    have hA0 : 0 ≤ A' N := NNReal.coe_nonneg _
    rw [div_pow, Real.sq_sqrt hDpos.le]
    have hA2 : A' N ^ 2 ≤ B N ^ 2 := by
      rw [← sq_abs (B N)]; exact pow_le_pow_left₀ hA0 hA 2
    have hB2 : B N ^ 2 ≤ 2 * (a1 ^ 2 * D.h N ^ (-((d : ℝ) / 2)) + a2 ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2) := by
      have e : (D.h N ^ (-((d : ℝ) / 4))) ^ 2 = D.h N ^ (-((d : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hhN.le]; ring_nf
      simp only [B]
      nlinarith [sq_nonneg (a1 * D.h N ^ (-((d : ℝ) / 4)) - a2 * (1 + Real.log (1 / D.h N))), e,
        mul_pow a1 (D.h N ^ (-((d : ℝ) / 4))) 2, mul_pow a2 (1 + Real.log (1 / D.h N)) 2]
    have e1 : D.h N ^ (-((d : ℝ) / 2)) * D.h N ^ (d : ℝ) = D.h N ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hhN]; ring_nf
    have e2 : D.h N ^ (-(d : ℝ)) * D.h N ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hhN]; simp
    rw [div_le_iff₀ hDpos]
    calc A' N ^ 2 ≤ 2 * (a1 ^ 2 * D.h N ^ (-((d : ℝ) / 2)) + a2 ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2) :=
          hA2.trans hB2
      _ = F N * (κ / 2 * D.h N ^ (-(d : ℝ))) := by
          simp only [F]
          field_simp
          rw [← e1]
          have e2' : D.h N ^ (d : ℝ) * D.h N ^ (-(d : ℝ)) = 1 := by rw [mul_comm]; exact e2
          linear_combination (-(4 * a1 ^ 2 * D.h N ^ (-((d : ℝ) / 2))) -
            4 * a2 ^ 2 * (1 + Real.log (1 / D.h N)) ^ 2) * e2'
      _ ≤ F N * Dn := by
          have hF0 : 0 ≤ F N := by simp only [F]; positivity
          exact mul_le_mul_of_nonneg_left hD hF0
  have hsq := (Real.continuous_sqrt.tendsto 0).comp hq2
  rw [Real.sqrt_zero] at hsq
  refine hsq.congr fun N => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _))

end Microergodic.C5b
