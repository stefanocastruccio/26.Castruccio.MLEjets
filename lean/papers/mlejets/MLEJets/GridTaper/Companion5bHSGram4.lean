import MLEJets.GridTaper.Companion5bHSGram3
import MLEJets.GridTaper.Companion5bOracleE
/-!
# Companion Theorem 5(b), HS (Gram part), the centring error `ĉ - c₀`

(supplement `app:unknownbeta`, Proposition `onestep`, step (d): "The centering term `2μ̃_0 log N a_0` is treated as part
of `S_0`; its dependence on `μ̃_0` contributes `2δμ_0 log N · O_P(1)`".)

* `card_K_le_gramDiag_last`: `#𝒦_N ≤ C·D^e_{N,ββ}` eventually (`#𝒦_N = O(h^{-d})`, `D^e_{ββ} ≍ h^{-d}` by
  `thm5b'_diag`);
* **`hc_of_cT`**: the hypothesis `hc` of `hsGramRand_tendsto`/`hcT_tendsto_of_deriv'` follows from
  `ĉ - c₀ = 2(μ̂_0 - μ_0) log N →P 0`;
* **`hcT_tendsto_of_deriv''`**: the Gram half of HS from the pilot rate, the deterministic mean-value inputs, the
  weighted `μ̃` errors and `ĉ - c₀ →P 0`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `#𝒦_N ≤ C·D^e_{N,ββ}` eventually. -/
theorem card_K_le_gramDiag_last (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C, ∀ᶠ N in atTop, ((D.K N).card : ℝ) ≤ C * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 :=
      integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    rw [e] at h; exact h
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  set κ : ℝ := μ 0 ^ 2 * (1 / 4) * (D.L / (2 * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  refine ⟨(D.c * D.L + 1) ^ d / κ, ?_⟩
  have hratio := (thm5b'_diag (μ := μ) R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hh1 : ∀ᶠ N in atTop, D.h N ≤ 1 :=
    (Mo.design.h_tendsto.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [hratio, hh1] with N hN hN1
  have hhN := hh N
  set den := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I
  have hden : 0 < den := by positivity
  have hG : den / 2 ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    have := (lt_div_iff₀ hden).1 hN
    linarith
  have hcard : ((D.K N).card : ℝ) ≤ (D.c * π / D.h N * D.L / π + 1) ^ d :=
    GaussianLean.TaperGrid.card_lat_le_of_norm_le hL (by positivity) (T := D.K N) fun m hm => Mo.norm_freq_le hm
  have e1 : D.c * π / D.h N * D.L / π + 1 = (D.c * D.L + D.h N) / D.h N := by field_simp
  rw [e1] at hcard
  have hcard2 : ((D.K N).card : ℝ) ≤ (D.c * D.L + 1) ^ d / D.h N ^ d := by
    refine hcard.trans ?_
    rw [div_pow]
    gcongr
  have e2 : (D.c * D.L + 1) ^ d / κ * (den / 2) = (D.c * D.L + 1) ^ d / D.h N ^ d := by
    simp only [den, κ, div_pow, mul_pow]
    field_simp
    ring
  calc ((D.K N).card : ℝ) ≤ (D.c * D.L + 1) ^ d / D.h N ^ d := hcard2
    _ = (D.c * D.L + 1) ^ d / κ * (den / 2) := e2.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

/-- `(x/x)² ≤ 1`. -/
lemma div_self_sq_le_one (x : ℝ) : (x / x) ^ 2 ≤ 1 := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · rw [div_self h, one_pow]

/-- Real-number step of `hc_of_cT`. -/
lemma weighted_sq_le {x g S c C : ℝ} (hx0 : 0 ≤ x) (hS0 : 0 ≤ S) (hS : S ≤ c) (hN : c ≤ C * g) :
    ‖x * ((Real.sqrt g)⁻¹ ^ 2 * S)‖ ≤ max C 0 * ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0, mul_comm (max C 0)]
  rw [abs_of_nonneg (mul_nonneg hx0 (mul_nonneg (sq_nonneg _) hS0))]
  refine mul_le_mul_of_nonneg_left ?_ hx0
  rw [inv_pow]
  rcases le_or_gt g 0 with hg | hg
  · rw [Real.sqrt_eq_zero'.2 hg]; simp
  · rw [Real.sq_sqrt hg.le, inv_mul_le_iff₀ hg]
    exact hS.trans (hN.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) hg.le).trans_eq (mul_comm _ _)))

/-- **The centring error**: `hc` of `hsGramRand_tendsto` from `ĉ - c₀ →P 0`. -/
theorem hc_of_cT (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hδc : TendstoInProb P atTop (fun N ω =>
      cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) 0) :
    TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
  obtain ⟨C, hC⟩ := card_K_le_gramDiag_last (μ := μ) R Mo A
  have hsq : TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2) 0 := by
    have h := hδc.continuousAt_comp (g := fun x : ℝ => x ^ 2) (continuous_pow 2).continuousAt
    rw [zero_pow two_ne_zero] at h
    exact h
  refine tendstoInProb_zero_iff.2 ((tendstoInProb_zero_iff.1 hsq).of_norm_le (max C 0) ?_)
  filter_upwards [hC] with N hN ω
  refine weighted_sq_le (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hN
  simpa using Finset.sum_le_sum (s := D.K N) fun k _ =>
    div_self_sq_le_one (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k)

/-- **HS, Gram half** (`Ĥ^c_N →P G_{e,c}`) from: the pilot rate; the deterministic mean-value inputs (ii)–(iii) of
`hsGramDet_unif_of_deriv`; the weighted `μ̃` errors of `hsGramRand_tendsto`; and `ĉ - c₀ →P 0`. -/
theorem hcT_tendsto_of_deriv'' (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (F' : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ → ℝ) (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hd : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      HasDerivAt (fun β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) (F' N k l x) x ∧
        |F' N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hδc : TendstoInProb P atTop (fun N ω =>
      cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) :=
  hcT_tendsto_of_deriv' R Mo A ξ βt hβ F' M hd hM hμ (hc_of_cT R Mo A ξ βt hδc)

end Microergodic.C5b
