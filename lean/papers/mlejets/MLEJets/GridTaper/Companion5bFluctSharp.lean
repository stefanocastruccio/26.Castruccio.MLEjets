import MLEJets.GridTaper.Companion5bFluctT
/-!
# Companion Theorem 5(b), HSs step (d): the `o_P` pilot rate absorbs the boundary logarithm

The paper (supplement, proof of Proposition `onestep`, step (d)) fixes a deterministic `ε_N` with
`P(|δβ| ≤ ε_N) → 1` and `ε_N = o(r_N)`, and bounds the second-order term by `δβ²N^{d/2}log³N = o_P(1)`.
With the deterministic window `|x - β| ≤ |r_N|` alone, `r_N²N^{d/2}(1+log N)³` is only `O(1)`
(`r_N = h^{d/4}log(1/h)^{-3/2}`), so the inputs (A3)/(B3) of `flucA_coord_littleOP`/`flucB_littleOP` must be
read with the sharper window. This file supplies that step (general), and the variants of parts (A), (B)
whose quadratic inputs are only `O(1)` / `O_P`, with eventual (in `N`) deterministic inputs:

* `isLittleOP_sharpen` (general): `X = o_P(r)` gives `0 < ε_N ≤ 1`, `ε_N → 0`, `X = o_P(ε_N r_N)`
  (from `exists_vanishing_of_isLittleOP`);
* `taylorLin_littleOP_ev` (general): `taylorLin_littleOP` with eventual inputs and `r_N²∑|e_k|W_k = O_P(1)`;
* `mvtLin_littleOP_ev` (general): `mvtLin_littleOP` with eventual inputs, `|r_N|∑|e_k|W_k = O_P(t_N)`, `u_Nt_N = O(1)`;
* **`flucA_coord_littleOP_ev`**, **`flucB_littleOP_ev`**: parts (A), (B) with these inputs.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

/-- **Sharpening an `o_P` rate** (general): `X = o_P(r)` gives a deterministic `0 < ε_N ≤ 1`, `ε_N → 0`, with
`X = o_P(ε_N r_N)`. -/
theorem isLittleOP_sharpen {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {X : ∀ N, Ω N → ℝ} {r : ℕ → ℝ} (h : IsLittleOP P atTop X r) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ (∀ N, ε N ≤ 1) ∧ Tendsto ε atTop (𝓝 0) ∧
      IsLittleOP P atTop X (fun N => ε N * r N) := by
  obtain ⟨c, hc0, hc, hP⟩ := exists_vanishing_of_isLittleOP h
  have hs : Tendsto (fun N => Real.sqrt (c N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hc
  refine ⟨fun N => min (Real.sqrt (c N)) 1, fun N => lt_min (Real.sqrt_pos.2 (hc0 N)) one_pos,
    fun N => min_le_right _ _, by simpa using hs.min (tendsto_const_nhds (x := (1 : ℝ))), fun η hη => ?_⟩
  refine tendsto_zero_of_eventually_le hP ?_
  filter_upwards [hs.eventually (gt_mem_nhds (lt_min hη one_pos))] with N hN
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hm : min (Real.sqrt (c N)) 1 = Real.sqrt (c N) := min_eq_left (hN.le.trans (min_le_right _ _))
  have hs0 := Real.sqrt_nonneg (c N)
  have hcs : c N ≤ η * Real.sqrt (c N) := by
    have := Real.mul_self_sqrt (hc0 N).le
    nlinarith [hN.le.trans (min_le_left η 1)]
  refine lt_of_le_of_lt ?_ hω
  simp only [norm_mul, hm, Real.norm_eq_abs, abs_of_nonneg hs0]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcs (abs_nonneg _)

/-- **`taylorLin_littleOP` with eventual deterministic inputs and an `O_P(1)` quadratic term** (general): the
window is sharpened by `isLittleOP_sharpen`. -/
theorem taylorLin_littleOP_ev {ι : Type*} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} (K : ℕ → Finset ι) (e : ∀ N, Ω N → ι → ℝ) (X : ∀ N, Ω N → ℝ)
    {β : ℝ} {r s : ℕ → ℝ} (F F1 F2 : ℕ → ι → ℝ → ℝ) (W : ℕ → ι → ℝ)
    (hX : IsLittleOP P atTop (fun N ω => X N ω - β) r)
    (hF0 : ∀ᶠ N in atTop, ∀ k ∈ K N, F N k β = 0)
    (hF : ∀ᶠ N in atTop, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (F N k) (F1 N k x) x)
    (hF1 : ∀ᶠ N in atTop, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (F1 N k) (F2 N k x) x)
    (hW : ∀ᶠ N in atTop, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → |F2 N k x| ≤ W N k)
    (hlin : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, F1 N k β * e N ω k) s)
    (hrs : (fun N => r N * s N) =O[atTop] (1 : ℕ → ℝ))
    (hquad : IsBigOP P atTop (fun N ω => r N ^ 2 * ∑ k ∈ K N, |e N ω k| * W N k) 1) :
    IsLittleOP P atTop (fun N ω => ∑ k ∈ K N, e N ω k * F N k (X N ω)) 1 := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((hF0.and hF).and hF1).and hW)
  obtain ⟨ε, hε0, hε1, hε, hXε⟩ := isLittleOP_sharpen hX
  set g : ℕ → Prop := fun N => N₀ ≤ N
  set G : ℕ → ι → ℝ → ℝ := fun N => if g N then F N else fun _ _ => 0
  set G1 : ℕ → ι → ℝ → ℝ := fun N => if g N then F1 N else fun _ _ => 0
  set G2 : ℕ → ι → ℝ → ℝ := fun N => if g N then F2 N else fun _ _ => 0
  set V : ℕ → ι → ℝ := fun N => if g N then W N else fun _ => 0
  have hwin : ∀ N x, |x - β| ≤ |ε N * r N| → |x - β| ≤ |r N| := fun N x hx => by
    refine hx.trans ?_
    rw [abs_mul, abs_of_pos (hε0 N)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hε1 N)
  have hev : ∀ᶠ N in atTop, g N := eventually_atTop.2 ⟨N₀, fun N h => h⟩
  have hlin' : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, G1 N k β * e N ω k) s :=
    hlin.congr_norm (hev.mono fun N hN ω => by simp only [G1, hN, ↓reduceIte])
  have hrs' : (fun N => ε N * r N * s N) =O[atTop] (1 : ℕ → ℝ) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N => by
      rw [one_mul, mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_pos (hε0 N)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hε1 N))).trans hrs
  have hε2 : IsLittleOP P atTop (fun N (_ : Ω N) => ε N ^ 2) 1 := by
    refine isLittleOP_of_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 ?_)
    simpa using hε.pow 2
  have hquad' : IsLittleOP P atTop (fun N ω => (ε N * r N) ^ 2 * ∑ k ∈ K N, |e N ω k| * V N k) 1 := by
    have h := hε2.of_norm_le_mul (W := fun N ω => (ε N * r N) ^ 2 * ∑ k ∈ K N, |e N ω k| * V N k)
      hquad 1 (hev.mono fun N hN ω => by
      simp only [V, hN, ↓reduceIte, one_mul, Real.norm_eq_abs]
      rw [← abs_mul]; exact le_of_eq (by ring_nf))
    simpa using h
  have h := taylorLin_littleOP K e X G G1 G2 V hXε
    (fun N k hk => by
      by_cases hN : g N
      · simp only [G, hN, ↓reduceIte]; exact (hN₀ N hN).1.1.1 k hk
      · simp only [G, hN, ↓reduceIte])
    (fun N k hk x hx => by
      by_cases hN : g N
      · simp only [G, G1, hN, ↓reduceIte]; exact (hN₀ N hN).1.1.2 k hk x (hwin N x hx)
      · simp only [G, G1, hN, ↓reduceIte]; exact hasDerivAt_const _ _)
    (fun N k hk x hx => by
      by_cases hN : g N
      · simp only [G1, G2, hN, ↓reduceIte]; exact (hN₀ N hN).1.2 k hk x (hwin N x hx)
      · simp only [G1, G2, hN, ↓reduceIte]; exact hasDerivAt_const _ _)
    (fun N k hk x hx => by
      by_cases hN : g N
      · simp only [G2, V, hN, ↓reduceIte]; exact (hN₀ N hN).2 k hk x (hwin N x hx)
      · simp [G2, V, hN, ↓reduceIte])
    hlin' hrs' hquad'
  exact h.congr_norm (hev.mono fun N hN ω => by simp only [G, hN, ↓reduceIte])

/-- **`mvtLin_littleOP` with eventual deterministic inputs and an `O_P` mean-value term** (general):
`|r_N|∑_k|e_k|W_k = O_P(t_N)` with `u_Nt_N = O(1)` (the window is sharpened by `isLittleOP_sharpen`). -/
theorem mvtLin_littleOP_ev {ι : Type*} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} (K : ℕ → Finset ι) (e : ∀ N, Ω N → ι → ℝ) (X U : ∀ N, Ω N → ℝ)
    {β : ℝ} {r s u t : ℕ → ℝ} (H H1 : ℕ → ι → ℝ → ℝ) (W : ℕ → ι → ℝ)
    (hX : IsLittleOP P atTop (fun N ω => X N ω - β) r) (hU : IsBigOP P atTop U u)
    (hH : ∀ᶠ N in atTop, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (H N k) (H1 N k x) x)
    (hW : ∀ᶠ N in atTop, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → |H1 N k x| ≤ W N k)
    (hlin : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, H N k β * e N ω k) s)
    (hus : Tendsto (fun N => u N * s N) atTop (𝓝 0))
    (hquad : IsBigOP P atTop (fun N ω => |r N| * ∑ k ∈ K N, |e N ω k| * W N k) t)
    (hut : (fun N => u N * t N) =O[atTop] (1 : ℕ → ℝ)) :
    IsLittleOP P atTop (fun N ω => U N ω * ∑ k ∈ K N, e N ω k * H N k (X N ω)) 1 := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hH.and hW)
  obtain ⟨ε, hε0, hε1, hε, hXε⟩ := isLittleOP_sharpen hX
  set g : ℕ → Prop := fun N => N₀ ≤ N
  set G : ℕ → ι → ℝ → ℝ := fun N => if g N then H N else fun _ _ => 0
  set G1 : ℕ → ι → ℝ → ℝ := fun N => if g N then H1 N else fun _ _ => 0
  set V : ℕ → ι → ℝ := fun N => if g N then W N else fun _ => 0
  have hwin : ∀ N x, |x - β| ≤ |ε N * r N| → |x - β| ≤ |r N| := fun N x hx => by
    refine hx.trans ?_
    rw [abs_mul, abs_of_pos (hε0 N)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hε1 N)
  have hev : ∀ᶠ N in atTop, g N := eventually_atTop.2 ⟨N₀, fun N h => h⟩
  have hlin' : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, G N k β * e N ω k) s :=
    hlin.congr_norm (hev.mono fun N hN ω => by simp only [G, hN, ↓reduceIte])
  have hεo : IsLittleOP P atTop (fun N (_ : Ω N) => ε N) 1 :=
    isLittleOP_of_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 hε)
  have hquad' : IsLittleOP P atTop (fun N ω => |ε N * r N| * ∑ k ∈ K N, |e N ω k| * V N k) t := by
    have h := hεo.of_norm_le_mul (W := fun N ω => |ε N * r N| * ∑ k ∈ K N, |e N ω k| * V N k)
      hquad 1 (hev.mono fun N hN ω => by
      simp only [V, hN, ↓reduceIte, one_mul, Real.norm_eq_abs]
      rw [← abs_mul, abs_mul (ε N), mul_assoc, abs_mul, abs_abs, abs_mul (ε N)])
    simpa only [one_mul] using h
  have h := mvtLin_littleOP K e X U G G1 V hXε hU
    (fun N k hk x hx => by
      by_cases hN : g N
      · simp only [G, G1, hN, ↓reduceIte]; exact (hN₀ N hN).1 k hk x (hwin N x hx)
      · simp only [G, G1, hN, ↓reduceIte]; exact hasDerivAt_const _ _)
    (fun N k hk x hx => by
      by_cases hN : g N
      · simp only [G1, V, hN, ↓reduceIte]; exact (hN₀ N hN).2 k hk x (hwin N x hx)
      · simp [G1, V, hN, ↓reduceIte])
    hlin' hus hquad' hut
  exact h.congr_norm (hev.mono fun N hN ω => by simp only [G, hN, ↓reduceIte])


variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Weighted absolute residual sums** (Markov): `V ≥ 0` deterministic with `∑_kV_{N,k} ≤ t_N` eventually gives
`∑_k|e_k|V_{N,k} = O_P(t_N)`. -/
theorem eK_wsum_isBigOP (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (V : ℕ → (Fin d → ℤ) → ℝ) (hV0 : ∀ N, ∀ k ∈ D.K N, 0 ≤ V N k) (t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, 0 < t N)
    (hVt : ∀ᶠ N in atTop, ∑ k ∈ D.K N, V N k ≤ t N) :
    IsBigOP P atTop (fun N ω => ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * V N k) t := by
  obtain ⟨C, hC0, hC⟩ := integral_abs_eK_le Mo ξ hξ
  refine isBigOP_of_integral_le_mul' (C := C)
    (fun N ω => Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _) (hV0 N k hk))
    (fun N => integrable_finsetSum _ fun k _ => (integrable_eK ξ hξ N k).abs.mul_const _) ht ?_
  filter_upwards [hVt] with N hN
  rw [integral_finsetSum _ fun k _ => (integrable_eK ξ hξ N k).abs.mul_const _]
  simp only [integral_mul_const]
  calc ∑ k ∈ D.K N, (∫ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ∂(P N)) * V N k
      ≤ ∑ k ∈ D.K N, C * V N k := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hC N k hk) (hV0 N k hk)
    _ = C * ∑ k ∈ D.K N, V N k := by rw [Finset.mul_sum]
    _ ≤ C * t N := mul_le_mul_of_nonneg_left hN hC0

/-- **Part (A) of step (d), coordinatewise, with the sharpened window**: as `flucA_coord_littleOP`, with eventual
deterministic inputs and only `r_N²D_ll^{-1/2}∑_kW_{N,k} ≤ B` (eventually) for the second-order term. -/
theorem flucA_coord_littleOP_ev (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (l : Fin (J + 2))
    (w1 w2 : ℕ → (Fin d → ℤ) → ℝ → ℝ) (W : ℕ → (Fin d → ℤ) → ℝ) (s : ℕ → ℝ) {B : ℝ}
    (hd1 : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (fun b => wK D bβ μ β N b k l) (w1 N k x) x)
    (hd2 : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → HasDerivAt (w1 N k) (w2 N k x) x)
    (hW : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → |w2 N k x| ≤ W N k)
    (hW0 : ∀ N, ∀ k ∈ D.K N, 0 ≤ W N k)
    (hs : ∀ᶠ N in atTop, 0 < s N)
    (hs1 : ∀ᶠ N in atTop, ∑ k ∈ D.K N,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * w1 N k β) ^ 2 ≤ s N ^ 2)
    (hrs : (fun N => pilotRateH D N * s N) =O[atTop] (1 : ℕ → ℝ))
    (hW2 : ∀ᶠ N in atTop, pilotRateH D N ^ 2 * ∑ k ∈ D.K N,
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * W N k ≤ B) :
    IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l) 1 := by
  set c : ℕ → ℝ := fun N => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹
  have hc0 : ∀ N, 0 ≤ c N := fun N => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlin := linStat_eK_isBigOP Mo ξ hξ (fun N k => c N * w1 N k β) s hs hs1
  have hquad0 := eK_wsum_isBigOP Mo ξ hξ (fun N k => pilotRateH D N ^ 2 * (c N * W N k))
    (fun N k hk => mul_nonneg (sq_nonneg _) (mul_nonneg (hc0 N) (hW0 N k hk))) (fun _ => max B 1)
    (Eventually.of_forall fun _ => lt_of_lt_of_le one_pos (le_max_right _ _))
    (hW2.mono fun N hN => by rw [← Finset.mul_sum]; exact hN.trans (le_max_left _ _))
  have hquad : IsBigOP P atTop (fun N ω => pilotRateH D N ^ 2 *
      ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * (c N * W N k)) 1 :=
    (hquad0.trans_isBigO (Asymptotics.isBigO_const_const (max B 1) one_ne_zero atTop)).congr_norm
      (Y := fun N ω => pilotRateH D N ^ 2 *
        ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * (c N * W N k))
      (Eventually.of_forall fun N ω => by
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring)
  have h := taylorLin_littleOP_ev (D.K) (fun N ω k => eK D bβ μ β N (ξ N ω).ofLp k)
    (fun N ω => βt N (ξ N ω).ofLp) (fun N k x => c N * wK D bβ μ β N x k l)
    (fun N k x => c N * w1 N k x) (fun N k x => c N * w2 N k x) (fun N k => c N * W N k) hβ
    (Eventually.of_forall fun N k _ => by simp [wK_true Mo N k])
    (hd1.mono fun N h k hk x hx => (h k hk x hx).const_mul (c N))
    (hd2.mono fun N h k hk x hx => (h k hk x hx).const_mul (c N))
    (hW.mono fun N h k hk x hx => by
      rw [abs_mul, abs_of_nonneg (hc0 N)]; exact mul_le_mul_of_nonneg_left (h k hk x hx) (hc0 N))
    (by simpa only [mul_comm] using hlin) hrs hquad
  refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, c]
  exact Finset.sum_congr rfl fun k _ => by ring


/-- **Part (B) of step (d) with the sharpened window**: as `flucB_littleOP`, with eventual deterministic inputs
and the mean-value term given by `|r_N|∑_kW_{ik} ≤ t_{i,N}` (eventually) with `u_Nt_{i,N} = O(1)`. -/
theorem flucB_littleOP_ev (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) {u : ℕ → ℝ}
    (hsc : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) u)
    (H1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ → ℝ) (W : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ)
    (s t : Fin (J + 1) → ℕ → ℝ)
    (hH : ∀ i, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (hB D bβ μ β N i k) (H1 i N k x) x)
    (hW : ∀ i, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → |H1 i N k x| ≤ W i N k)
    (hW0 : ∀ i N, ∀ k ∈ D.K N, 0 ≤ W i N k)
    (hs : ∀ i, ∀ᶠ N in atTop, 0 < s i N)
    (hs1 : ∀ i, ∀ᶠ N in atTop, ∑ k ∈ D.K N, hB D bβ μ β N i k β ^ 2 ≤ s i N ^ 2)
    (hus : ∀ i, Tendsto (fun N => u N * s i N) atTop (𝓝 0))
    (ht : ∀ i, ∀ᶠ N in atTop, 0 < t i N)
    (hWt : ∀ i, ∀ᶠ N in atTop, |pilotRateH D N| * ∑ k ∈ D.K N, W i N k ≤ t i N)
    (hut : ∀ i, (fun N => u N * t i N) =O[atTop] (1 : ℕ → ℝ)) :
    IsLittleOP P atTop (fun N ω =>
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m * nuK D bβ β N (βt N (ξ N ω).ofLp) m *
          muPart D bβ μ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp m) 1 := by
  have P0 := Mo.pgramInputs
  set U : Fin (J + 1) → ∀ N, Ω N → ℝ := fun i N ω =>
    Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp i - μ i)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (J + 1))), IsLittleOP P atTop (fun N ω => U i N ω *
      ∑ k ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp k * hB D bβ μ β N i k (βt N (ξ N ω).ofLp)) 1 := by
    intro i _
    have hU := muRate_of_score R Mo A ξ βt hβ hsc i
    have hlin := linStat_eK_isBigOP Mo ξ hξ (fun N k => hB D bβ μ β N i k β) (s i) (hs i) (hs1 i)
    have hq0 := eK_wsum_isBigOP Mo ξ hξ (fun N k => |pilotRateH D N| * W i N k)
      (fun N k hk => mul_nonneg (abs_nonneg _) (hW0 i N k hk)) (t i) (ht i)
      ((hWt i).mono fun N hN => by rw [← Finset.mul_sum]; exact hN)
    have hq : IsBigOP P atTop (fun N ω => |pilotRateH D N| *
        ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * W i N k) (t i) :=
      hq0.congr_norm (Eventually.of_forall fun N ω => by
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring)
    exact mvtLin_littleOP_ev D.K (fun N ω k => eK D bβ μ β N (ξ N ω).ofLp k) (fun N ω => βt N (ξ N ω).ofLp)
      (U i) (fun N => hB D bβ μ β N i) (H1 i) (W i) hβ hU (hH i) (hW i) hlin (hus i) hq (hut i)
  refine (isLittleOP_finset_sum Finset.univ hterm).congr_norm ?_
  have hpos : ∀ i : Fin (J + 1), ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (aE D bβ N μ β) i.castSucc := fun i =>
    ((P0.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm).eventually_gt_atTop 0
  filter_upwards [eventually_all.2 hpos] with N hN ω
  congr 1
  simp only [U, hB, muPart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hs0 : Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) ≠ 0 :=
    (Real.sqrt_pos.2 (hN i)).ne'
  field_simp

end Microergodic.C5b
