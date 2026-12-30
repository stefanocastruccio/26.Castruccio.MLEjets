import MLEJets.GridTaper.Companion5bG2
/-!
# Companion Theorem 5(b), step (b): the pilot fit `μ̃` at the random `β̃`, reduced to its score

(supplement `app:unknownbeta`, Proposition `onestep`, step (b): "Since `μ̃` uses the random `β̃` ... the stochastic part of
these bounds needs uniformity in `β'`".)

With `a(β') = (B^h_j(·;β')/B^h_0(·;β'))_j` and the true normalization `D = D_N(β)`:
* `muTilde_score_form` (exact): `D^{1/2}(μ̃ - μ) = Ĝ(β̃)⁻¹ ŝ_μ(β̃)`, `Ĝ(β') = D^{-1/2}∑_k a(β')a(β')ᵀD^{-1/2}`,
  `ŝ_μ(β') = D^{-1/2}∑_k a_k(β'){Z_k(β') - a_k(β')ᵀμ}` (`scoreMu`);
* **`gmuT_tendsto`**: `Ĝ(β̃) →P G_c` from the pilot rate (mean value theorem + G1, no new input);
* **`muRate_of_score`**: `ŝ_μ(β̃) = O_P(N^a)` ⇒ `D_{jj}^{1/2}(μ̃_j - μ_j) = O_P(N^a)`;
* **`hcT0_tendsto_of_scoreMu`**: the Gram half of HS0 from the pilot rate and `ŝ_μ(β̃) = O_P(N^a)`, `a < d/2`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology ENNReal

noncomputable section

namespace Microergodic.C5b

section General

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}

/-- If `‖X‖ ≤ ‖Y‖` on events of probability `→ 1` and `Y = O_P(r)`, then `X = O_P(r)`. -/
theorem isBigOP_of_le_on {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {X : ∀ N, Ω N → E} {Y : ∀ N, Ω N → F} {r : ℕ → ℝ} (A : ∀ N, Set (Ω N))
    (hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0)) (hXY : ∀ᶠ N in atTop, ∀ ω ∈ A N, ‖X N ω‖ ≤ ‖Y N ω‖)
    (hY : IsBigOP P atTop Y r) : IsBigOP P atTop X r := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨M, ?_⟩
  filter_upwards [hM, hA.eventually (Iic_mem_nhds (ENNReal.half_pos hδ.ne')), hXY] with N hN hAN hXYN
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hN hAN).trans (ENNReal.add_halves δ).le))
  by_cases hωA : ω ∈ A N
  · left; simp only [Set.mem_ofPred_eq] at hω ⊢; exact lt_of_lt_of_le hω (hXYN ω hωA)
  · right; exact hωA

end General

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- The normalized Gram matrix of the regressors at `β'`, normalized at the truth `β`. -/
def gmuT (N : ℕ) (βt : ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  invSqrtD (D.K N) ((withBasis D (bβ β)).a N) * gramOn (D.K N) ((withBasis D (bβ βt)).a N) *
    invSqrtD (D.K N) ((withBasis D (bβ β)).a N)

/-- The normalized least-squares score of the pilot fit at `β'`. -/
def scoreMu (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 1) → ℝ :=
  invSqrtD (D.K N) ((withBasis D (bβ β)).a N) *ᵥ ∑ m ∈ D.K N,
    (Zk D bβ N βt y m - (withBasis D (bβ βt)).a N m ⬝ᵥ μ) • (withBasis D (bβ βt)).a N m

/-- **The pilot fit in score form** (exact). -/
theorem muTilde_score_form (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) ((withBasis D (bβ βt)).a N)).det)
    (hδ : ∀ j, 0 < gramDiag (D.K N) ((withBasis D (bβ β)).a N) j) :
    diagonal (fun j => Real.sqrt (gramDiag (D.K N) ((withBasis D (bβ β)).a N) j)) *ᵥ
        (muTilde D bβ N βt y - μ) = (gmuT D bβ β N βt)⁻¹ *ᵥ scoreMu D bβ μ β N βt y := by
  have e := ls_normalized_error (gramOn (D.K N) ((withBasis D (bβ βt)).a N)) hH _ hδ
    (∑ m ∈ D.K N, Zk D bβ N βt y m • (withBasis D (bβ βt)).a N m) μ
  have hs : ∑ m ∈ D.K N, Zk D bβ N βt y m • (withBasis D (bβ βt)).a N m -
      gramOn (D.K N) ((withBasis D (bβ βt)).a N) *ᵥ μ = ∑ m ∈ D.K N,
        (Zk D bβ N βt y m - (withBasis D (bβ βt)).a N m ⬝ᵥ μ) • (withBasis D (bβ βt)).a N m := by
    rw [gramOn_mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
  rw [hs] at e
  exact e

end Defs

/-- **`Ĝ(β̃) →P G_c`** from the pilot rate (mean value theorem with the G1 bound on `∂_β a_j`). -/
theorem gmuT_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) :
    TendstoInProb P atTop (fun N ω => toPi (gmuT D bβ β N (βt N (ξ N ω).ofLp)))
      (toPi (gridGc (eβ β) β γ D.c)) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  set m := min (min (β - lo) (hi - β)) (min ((2 * β - d) / 2) ((d : ℝ) / 2))
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
    (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ (d : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := m / 32
  have hρ : 0 < ρ := by positivity
  have hlo' : lo < β - ρ := by simp only [ρ]; linarith
  have hhi' : β + ρ < hi := by simp only [ρ]; linarith
  have hd : (d : ℝ) < 2 * (β - ρ) - ρ := by simp only [ρ]; linarith
  obtain ⟨Cg, -, h₁, hh₁, hG⟩ := gradmDeriv_le (μ := μ) Mo A hρ.le hlo' hhi' hρ hd
  have hθ : 0 ≤ 8 * ρ + 2 * ρ := by positivity
  have hθd : 2 * (8 * ρ + 2 * ρ) < (d : ℝ) / 2 := by simp only [ρ]; linarith
  have hsum := g1_sum_tendsto (μ := μ) R Mo A hθ hθd Cg
  set W := withBasis D (bβ β)
  set Mk : ℕ → (Fin d → ℤ) → Fin (J + 1) → ℝ := fun N k j =>
    Cg * (1 + ‖freqPt D.L k‖) ^ (-(γ j) + (8 * ρ + 2 * ρ))
  -- the restricted sum is dominated by the full G1 sum
  have hsub : ∀ N, ∑ k ∈ D.K N, ∑ j, ((Real.sqrt (gramDiag (D.K N) (W.a N) j))⁻¹ * Mk N k j) ^ 2 ≤
      ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        (Cg * (1 + ‖freqPt D.L k‖) ^ (-(snoc γ 0 l) + (8 * ρ + 2 * ρ)))) ^ 2 := fun N =>
    Finset.sum_le_sum fun k _ => by
      rw [Fin.sum_univ_castSucc (n := J + 1)]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (sq_nonneg _))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gramDiag_aE_castSucc, snoc_castSucc]; rfl
  have hsmall : ∀ᶠ N in atTop, |pilotRateH D N| < ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  have hh : ∀ᶠ N in atTop, D.h N ≤ h₁ :=
    (Mo.design.h_tendsto.eventually (gt_mem_nhds hh₁)).mono fun _ h => h.le
  refine gram_tendstoInProb_of_perturb (fun N => D.K N) (fun N => W.a N)
    (fun N ω => (withBasis D (bβ (βt N (ξ N ω).ofLp))).a N) _ Mo.pgramInputs.normGram_tendsto ?_
  refine tendstoInProb_comp_of_unif (P := P) β (pilotRateH D)
    (fun N b => ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (W.a N) l))⁻¹ *
      ((withBasis D (bβ b)).a N k l - W.a N k l)) ^ 2) (fun N ω => βt N (ξ N ω).ofLp) hβ ?_
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hsmall, hh, (tendsto_order.1 hsum).2 ε hε] with N hrN hhN hSN b hb
  rw [one_mul] at hb
  have h0 : 0 ≤ ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (W.a N) l))⁻¹ *
      ((withBasis D (bβ b)).a N k l - W.a N k l)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg h0]
  have hder : ∀ k ∈ D.K N, ∀ l : Fin (J + 1), ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      HasDerivAt (fun x => (withBasis D (bβ x)).a N k l) (gradmDeriv D bβ μ N k l.castSucc x) x ∧
        |gradmDeriv D bβ μ N k l.castSucc x| ≤ Mk N k l := by
    intro k hk l x hx
    have hxρ : x ∈ Icc (β - ρ) (β + ρ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxI : x ∈ Set.Ioo lo hi := ⟨by linarith [hxρ.1], by linarith [hxρ.2]⟩
    have hxd : (d : ℝ) < 2 * x := by linarith [hxρ.1]
    have hB0 : Bh D bβ N x 0 k ≠ 0 := (Bh0_pos_of_mem Mo A hγ hxI hxd N k).ne'
    refine ⟨?_, ?_⟩
    · have := (A.hasDerivAt_Bh hγ hxI hxd l D N k).div (A.hasDerivAt_Bh hγ hxI hxd 0 D N k) hB0
      simp only [gradmDeriv, Fin.lastCases_castSucc]
      exact this
    · have := hG N hhN k hk x hxρ l.castSucc
      simpa [snoc_castSucc, Mk] using this
  have hmv := sqErr_le_of_deriv (D.K N) (fun l => (Real.sqrt (gramDiag (D.K N) (W.a N) l))⁻¹)
    (fun k l x => (withBasis D (bβ x)).a N k l) (fun k l x => gradmDeriv D bβ μ N k l.castSucc x)
    (Mk N) β |pilotRateH D N| b hder hb
  refine hmv.trans_lt (lt_of_le_of_lt ?_ hSN)
  have hS0 : 0 ≤ ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (W.a N) l))⁻¹ * Mk N k l) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2 : (b - β) ^ 2 ≤ pilotRateH D N ^ 2 := by
    rw [← sq_abs (pilotRateH D N), ← sq_abs (b - β)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact mul_le_mul hb2 (hsub N) hS0 (sq_nonneg _)

/-- **`μ̃` rate from its score**: `ŝ_μ(β̃) = O_P(N^a)` gives `D_{jj}^{1/2}(μ̃_j - μ_j) = O_P(N^a)` for every `j`. -/
theorem muRate_of_score (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) {r : ℕ → ℝ}
    (hs : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) r) (j : Fin (J + 1)) :
    IsBigOP P atTop (fun N ω => Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc) *
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j)) r := by
  set G := gridGc (eβ β) β γ D.c
  have PI := Mo.pgramInputs
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 PI.gram_posDef.det_pos.ne'
  have hA := gmuT_tendsto R Mo A ξ βt hβ
  have hinvc := continuousAt_matrix_inv_pi G hGu
  have hAi : IsBigOP P atTop (fun N ω => toPi (gmuT D bβ β N (βt N (ξ N ω).ofLp))⁻¹) 1 :=
    (hA.continuousAt_comp hinvc).isBigOP
  have hV : IsBigOP P atTop (fun N ω => (gmuT D bβ β N (βt N (ξ N ω).ofLp))⁻¹ *ᵥ
      scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (1 * r) :=
    hAi.of_norm_le_mul hs (J + 1 : ℕ) (Eventually.of_forall fun N ω => norm_mulVec_le_pi _ _)
  rw [one_mul] at hV
  set S : ∀ N, Set (Ω N) := fun N =>
    {ω | IsUnit (gramOn (D.K N) ((withBasis D (bβ (βt N (ξ N ω).ofLp))).a N)).det}
  have hSc : Tendsto (fun N => P N (S N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (prob_det_zero _ G hGu hA) (fun _ => zero_le) fun N => measure_mono fun ω hω => ?_
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω
    simp only [Set.mem_ofPred_eq, gmuT, det_mul, hω]
    ring
  have hpos : ∀ᶠ N in atTop, ∀ l, 0 < gramDiag (D.K N) ((withBasis D (bβ β)).a N) l :=
    eventually_all.2 fun l => (PI.diag_tendsto l).eventually_gt_atTop 0
  refine isBigOP_of_le_on S hSc ?_ hV
  filter_upwards [hpos] with N hN ω hω
  have e := muTilde_score_form D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp hω hN
  rw [← e]
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ j)
  rw [mulVec_diagonal, gramDiag_aE_castSucc]
  rfl

/-- **The Gram half of HS0 from the pilot rate and the score of the pilot fit**: `ŝ_μ(β̃) = O_P(N^a)`, `a < d/2`. -/
theorem hcT0_tendsto_of_scoreMu (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hs : ∃ a < (d : ℝ) / 2, IsBigOP P atTop
      (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (fun N => Nh D N ^ a)) :
    TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  obtain ⟨a, ha, h⟩ := hs
  exact hcT0_tendsto_of_muRate R Mo A ξ βt hβ ⟨a, ha, muRate_of_score R Mo A ξ βt hβ h⟩

/-- **`Thm5b'` from HB, the score of the pilot fit (`ŝ_μ(β̃) = O_P(N^a)`, `a < d/2`; step (b)) and the score half
of HS0 (`ŝ^{c₀} - s^e = o_P(1)`; steps (a), (c), (d))**: the Gram half of HS0 (G1, G2 weight, `Ĝ(β̃) →P G_c`) is
proved. -/
theorem thm5b'_of_HB_scoreMu
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HSμ : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        ∃ a < (d : ℝ) / 2, IsBigOP P atTop
          (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (fun N => Nh D N ^ a))
    (HSs : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_HB_HS0 HB fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ =>
    ⟨hcT0_tendsto_of_scoreMu R Mo A ξ βt hβ (HSμ R Mo A Ω mΩ P ξ hξ βt hβm hβ),
      HSs R Mo A Ω mΩ P ξ hξ βt hβm hβ⟩

end Microergodic.C5b
