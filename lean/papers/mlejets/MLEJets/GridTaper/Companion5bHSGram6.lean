import MLEJets.GridTaper.Companion5bHSGram5
/-!
# Companion Theorem 5(b), HS (Gram part), only the size of the derivatives remains

* `pilotRateH_tendsto`: `h^{d/4}log(1/h)^{-3/2} → 0`;
* `gradmDeriv`: the explicit derivative of `β' ↦ Q(c₀)∇m_k(μ, β')` (coordinatewise, from `HSGram5`);
* **`hcT_tendsto_of_bound`**: `Ĥ^c_N →P G_{e,c}` from
  - the pilot rate `β̃ - β = o_P(h^{d/4}log^{-3/2})`;
  - (size) `|gradmDeriv N k l x| ≤ M_{N,k,l}` on `|x - β| ≤ h^{d/4}log^{-3/2}` and
    `(h^{d/4}log^{-3/2})² ∑_k ∑_l (D^e_{ll})^{-1}M_{N,k,l}² → 0`;
  - the weighted `μ̃` errors `δμ_j² W_j(β̃) →P 0`;
  - `ĉ - c₀ →P 0`.
  The differentiability is discharged from Assumption 4 (`AssD.hasDerivAt_Bh`, `AssD.hasDerivAt_dBh`) and the
  positivity of `B^h_0(k;β')` (`Bh0_pos_of_mem`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `h^{d/4} log(1/h)^{-3/2} → 0`. -/
theorem pilotRateH_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    Tendsto (pilotRateH D) atTop (𝓝 0) := by
  have hh : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall Mo.design.h_pos⟩
  have hd : (0 : ℝ) < (d : ℝ) / 4 := by have := Mo.d_pos; positivity
  have h1 : Tendsto (fun N => D.h N ^ ((d : ℝ) / 4)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 4) (Or.inr hd.le)).tendsto).comp Mo.design.h_tendsto
    rw [Real.zero_rpow hd.ne'] at this
    exact this
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / D.h N) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hh).congr fun N => (one_div _).symm
    exact Real.tendsto_log_atTop.comp this
  have h2 : Tendsto (fun N => Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hlog
  have := h1.mul h2
  rw [mul_zero] at this
  exact this

/-- The explicit derivative of `β' ↦ Q(c₀)∇m_k(μ, β')` at `x`. -/
def gradmDeriv (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ)
    (k : Fin d → ℤ) (l : Fin (J + 2)) (x : ℝ) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ)
    (∑ j, μ j * ((gridB (fun ω => iteratedDeriv 2 (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N)
            (freqPt D.L k) * Bh D bβ N x 0 k - dBh D bβ N x j k * dBh D bβ N x 0 k) / Bh D bβ N x 0 k ^ 2) +
        cTrue D μ N * ((dBh D bβ N x 0 k * Bh D bβ N x 0 k - Bh D bβ N x 0 k * dBh D bβ N x 0 k) /
          Bh D bβ N x 0 k ^ 2))
    (fun i => (dBh D bβ N x i k * Bh D bβ N x 0 k - Bh D bβ N x i k * dBh D bβ N x 0 k) /
        Bh D bβ N x 0 k ^ 2) l

/-- **HS, Gram half**: `Ĥ^c_N →P G_{e,c}` from the pilot rate, the size of `gradmDeriv`, the weighted `μ̃` errors
and `ĉ - c₀ →P 0`. -/
theorem hcT_tendsto_of_bound (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hMb : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      |gradmDeriv D bβ μ N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hδc : TendstoInProb P atTop (fun N ω =>
      cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  have hγ : ∀ j, 0 ≤ γ j := fun j => by
    have := Mo.gamma_mono.monotone (Fin.zero_le j); rw [Mo.gamma_zero] at this; exact this
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  set ρ := min (min (β - lo) (hi - β)) ((2 * β - d) / 2) / 2
  have hρ : 0 < ρ := by
    have := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)) (show 0 < (2 * β - d) / 2 by linarith)
    positivity
  have hρ1 : 2 * ρ ≤ β - lo := by
    have := min_le_left (min (β - lo) (hi - β)) ((2 * β - d) / 2)
    have := min_le_left (β - lo) (hi - β); simp only [ρ]; linarith
  have hρ2 : 2 * ρ ≤ hi - β := by
    have := min_le_left (min (β - lo) (hi - β)) ((2 * β - d) / 2)
    have := min_le_right (β - lo) (hi - β); simp only [ρ]; linarith
  have hρ3 : 2 * ρ ≤ (2 * β - d) / 2 := by
    have := min_le_right (min (β - lo) (hi - β)) ((2 * β - d) / 2); simp only [ρ]; linarith
  have hsmall : ∀ᶠ N in atTop, |pilotRateH D N| < ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  refine hcT_tendsto_of_deriv'' R Mo A ξ βt hβ (gradmDeriv D bβ μ) M ?_ hM hμ hδc
  filter_upwards [hMb, hsmall] with N hN hrN k hk l x hx
  refine ⟨?_, hN k hk l x hx⟩
  have hxlo : β - ρ ≤ x := by linarith [hx.1]
  have hxhi : x ≤ β + ρ := by linarith [hx.2]
  have hxI : x ∈ Set.Ioo lo hi := ⟨by linarith, by linarith⟩
  have hxd : (d : ℝ) < 2 * x := by linarith
  have hB0 : Bh D bβ N x 0 k ≠ 0 := (Bh0_pos_of_mem Mo A hγ hxI hxd N k).ne'
  induction l using Fin.lastCases with
  | last =>
    simp only [gradmDeriv, Fin.lastCases_last]
    exact hasDerivAt_Qc_gradm_last A hγ hxI hxd _ N k hB0
  | cast i =>
    simp only [gradmDeriv, Fin.lastCases_castSucc]
    exact hasDerivAt_Qc_gradm_cast A hγ hxI hxd _ N k hB0 i

/-- `ĉ - c₀ = 2 log N · (μ̂_0 - μ_0)`. -/
lemma cT_sub_cTrue (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    cT D bβ N βt y - cTrue D μ N = 2 * Real.log (Nh D N) * (gnStep D bβ N βt y 0 - μ 0) := by
  simp only [cT, cTrue]; ring

/-- **G3 from a rate for `μ̂_0`**: `μ̂_0 - μ_0 = o_P(1/log N)` gives `ĉ - c₀ →P 0`. -/
theorem hδc_of_rate {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (h : IsLittleOP P atTop (fun N ω => gnStep D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - μ 0)
      (fun N => (Real.log (Nh D N))⁻¹)) :
    TendstoInProb P atTop (fun N ω =>
      cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) 0 := by
  rw [tendstoInProb_zero_iff]
  intro ε hε
  refine tendsto_zero_of_eventually_le (h (ε / 2) (by positivity)) (Eventually.of_forall fun N => ?_)
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hω ⊢
  rw [cT_sub_cTrue, abs_mul, abs_mul, abs_two] at hω
  set L := |Real.log (Nh D N)|
  set X := |gnStep D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0 - μ 0|
  rw [abs_inv]
  have hL0 : 0 ≤ L := abs_nonneg _
  rcases eq_or_lt_of_le hL0 with hL | hL
  · rw [← hL] at hω; simp at hω; linarith
  · rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hL]
    nlinarith

end Microergodic.C5b
