import MLEJets.GridTaper.Companion5bHSGram
/-!
# Companion Theorem 5(b), HS (Gram part), splitting the regressor perturbation

(supplement `app:unknownbeta`, Proposition `onestep`, step (d), "the replacement of `𝓗^c(θ̃)` by `𝓗^c(θ)` ... is
deterministic given `θ̃`".)

The perturbation `hsGramErr` of `HSGram` is split, by `(x + y)² ≤ 2x² + 2y²`, into
* `hsGramDet N β'`: the **deterministic** perturbation at `(μ, β')` with the true centring `c₀ = 2μ_0 log N`,
  evaluated at `β' = β̃` — handled by `tendstoInProb_comp_of_unif` (a deterministic bound, uniform over
  `|β' - β| ≤ δ·h^{d/4}log^{-3/2}`, plus the pilot rate);
* `hsGramRand`: the **`μ̃` / `ĉ` part**, which lives in the `β`-coordinate only (`hsGramRand_eq`):
  `D^e_{ββ}{}^{-1} ∑_k {∑_j (μ̃_j - μ_j) ∂_βB_j(k;β̃)/B_0(k;β̃) + (ĉ - c₀) B_0(k;β̃)/B_0(k;β̃)}²`.

Main result: **`hcT_tendsto_of_split`**.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

section General

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}

/-- **Plug-in of a consistent estimator into a locally uniformly small deterministic family**: if
`X_N - β = o_P(r_N)` and, for every `ε > 0`, some `δ > 0` makes `|F_N(b)| < ε` eventually, uniformly on
`|b - β| ≤ δ|r_N|`, then `F_N(X_N) →P 0`. -/
theorem tendstoInProb_comp_of_unif (β : ℝ) (r : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (X : ∀ N, Ω N → ℝ)
    (hX : IsLittleOP P atTop (fun N ω => X N ω - β) r)
    (hF : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ b, |b - β| ≤ δ * |r N| → |F N b| < ε) :
    TendstoInProb P atTop (fun N ω => F N (X N ω)) 0 := by
  intro ε hε
  obtain ⟨δ, hδ, hN⟩ := hF ε hε
  refine tendsto_zero_of_eventually_le (hX δ hδ) ?_
  filter_upwards [hN] with N hN
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  by_contra hcon
  exact absurd hω (not_le.2 (hN _ (not_lt.1 hcon)))

/-- Domination for convergence in probability to `0`. -/
theorem tendstoInProb_zero_of_le {X Y : ∀ N, Ω N → ℝ} (hY : TendstoInProb P atTop Y 0)
    (hXY : ∀ N ω, |X N ω| ≤ |Y N ω|) : TendstoInProb P atTop X 0 :=
  tendstoInProb_zero_iff.2 <| (tendstoInProb_zero_iff.1 hY).of_norm_le 1
    (Eventually.of_forall fun N ω => by simpa [Real.norm_eq_abs] using hXY N ω)

variable {ι : Type*} {p : ℕ}

/-- `∑_k ∑_l (s_l(v_{kl} - a_{kl}))² ≤ 2∑∑(s_l(w_{kl} - a_{kl}))² + 2∑∑(s_l(v_{kl} - w_{kl}))²`. -/
lemma sqErr_split (K : Finset ι) (s : Fin p → ℝ) (v w a : ι → Fin p → ℝ) :
    ∑ k ∈ K, ∑ l, (s l * (v k l - a k l)) ^ 2 ≤
      2 * ∑ k ∈ K, ∑ l, (s l * (w k l - a k l)) ^ 2 + 2 * ∑ k ∈ K, ∑ l, (s l * (v k l - w k l)) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  nlinarith [sq_nonneg (s l * (w k l - a k l) - s l * (v k l - w k l))]

end General

variable {d J : ℕ}

/-- `(Qv)_l = v_l + c v_0 [l = β]`. -/
lemma Qc_mulVec_apply (c : ℝ) (v : Fin (J + 2) → ℝ) (l : Fin (J + 2)) :
    (Qc (J := J) c *ᵥ v) l = v l + if l = Fin.last (J + 1) then c * v 0 else 0 := by
  simp only [Qc, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec]
  split_ifs <;> simp_all

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- The true centring constant `c₀ = 2μ_0 log N`. -/
def cTrue (N : ℕ) : ℝ := 2 * μ 0 * Real.log (Nh D N)

/-- The deterministic regressor perturbation at `(μ, β')`, centring `c₀`:
`∑_k ‖D^{e -1/2}(Q(c₀)∇m_k(μ, β') - a^e_k)‖²`. -/
def hsGramDet (N : ℕ) (β' : ℝ) : ℝ :=
  ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
    ((Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l - aE D bβ N μ β k l)) ^ 2

/-- The random (`μ̃`, `ĉ`) part of the regressor perturbation. -/
def hsGramRand (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : ℝ :=
  ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
    ((Qc (cT D bβ N βt y) *ᵥ gT D bβ N βt y k) l - (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ βt k) l)) ^ 2

lemma hsGramErr_le (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    hsGramErr D bβ μ β N βt y ≤ 2 * hsGramDet D bβ μ β N βt + 2 * hsGramRand D bβ μ β N βt y :=
  sqErr_split _ _ _ _ _

/-- **The random part lives in the `β`-coordinate only.** -/
lemma hsGramRand_eq (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    hsGramRand D bβ μ β N βt y =
      ∑ k ∈ D.K N, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        (∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k +
          (cT D bβ N βt y - cTrue D μ N) * (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k))) ^ 2 := by
  unfold hsGramRand
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Fin.last (J + 1))]
  · congr 2
    rw [Qc_mulVec_apply, Qc_mulVec_apply, ite_eq_left rfl, ite_eq_left rfl]
    have h0 : (0 : Fin (J + 2)) = Fin.castSucc 0 := rfl
    simp only [gT, gradm, snoc, h0, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [sub_mul, sub_div, Finset.sum_sub_distrib]
    ring
  · intro l _ hl
    obtain ⟨i, rfl⟩ : ∃ i : Fin (J + 1), i.castSucc = l := Fin.exists_castSucc_eq.2 hl
    rw [Qc_mulVec_apply, Qc_mulVec_apply, ite_eq_right hl, ite_eq_right hl]
    simp [gT, gradm, snoc, Fin.snoc_castSucc]
  · simp

/-- **Bound on the random part** by the pilot errors `δμ_j = μ̃_j - μ_j` and `δc = ĉ - c₀`, each times a weight
evaluated at `β̃`: `hsGramRand ≤ 2(J+1)∑_j δμ_j² W_j(β̃) + 2δc² W_c(β̃)`, with
`W_j = D^e_{ββ}{}^{-1}∑_k (∂_βB_j/B_0)²`, `W_c = D^e_{ββ}{}^{-1}∑_k (B_0/B_0)²`. -/
lemma hsGramRand_le (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    hsGramRand D bβ μ β N βt y ≤
      2 * (J + 1) * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 *
          ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
            ∑ k ∈ D.K N, (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2) +
        2 * (cT D bβ N βt y - cTrue D μ N) ^ 2 *
          ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
            ∑ k ∈ D.K N, (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k) ^ 2) := by
  rw [hsGramRand_eq]
  set s := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹
  set δc := cT D bβ N βt y - cTrue D μ N
  have hk : ∀ k ∈ D.K N, (s * (∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k +
      δc * (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k))) ^ 2 ≤
      2 * (J + 1) * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 * (s ^ 2 * (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2) +
        2 * δc ^ 2 * (s ^ 2 * (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k) ^ 2) := by
    intro k _
    set A := ∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k
    set B := δc * (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k)
    have hA : A ^ 2 ≤ (J + 1) * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 *
        (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j => (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at this
      refine this.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have e1 : ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 * (s ^ 2 * (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2) =
        s ^ 2 * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 * (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have hs := sq_nonneg s
    have hB : B ^ 2 = δc ^ 2 * (Bh D bβ N βt 0 k / Bh D bβ N βt 0 k) ^ 2 := by simp only [B]; ring
    nlinarith [sq_nonneg (A - B), mul_le_mul_of_nonneg_left hA hs, mul_nonneg hs (sq_nonneg (A - B))]
  refine (Finset.sum_le_sum hk).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  · rw [← Finset.mul_sum]

end Defs

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **HS, Gram half, split**: `Ĥ^c_N →P G_{e,c}` from
* (det) the deterministic perturbation `hsGramDet N β'` is small uniformly on `|β' - β| ≤ δ·h^{d/4}log^{-3/2}`;
* (rand) the `μ̃`/`ĉ` part `hsGramRand →P 0`;
together with the pilot rate. -/
theorem hcT_tendsto_of_split (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hdet : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ b, |b - β| ≤ δ * |pilotRateH D N| →
      |hsGramDet D bβ μ β N b| < ε)
    (hrand : TendstoInProb P atTop (fun N ω => hsGramRand D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  refine hcT_tendsto_of_perturb R Mo A ξ βt ?_
  have hD := tendstoInProb_comp_of_unif (P := P) β (pilotRateH D) (hsGramDet D bβ μ β)
    (fun N ω => βt N (ξ N ω).ofLp) hβ hdet
  have hS : TendstoInProb P atTop (fun N ω => 2 * hsGramDet D bβ μ β N (βt N (ξ N ω).ofLp) +
      2 * hsGramRand D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 0 := by
    simpa using ((tendstoInProb_const (P := P) (l := atTop) (2 : ℝ)).smul hD).add
      ((tendstoInProb_const (P := P) (l := atTop) (2 : ℝ)).smul hrand)
  refine tendstoInProb_zero_of_le hS fun N ω => ?_
  have h0 : 0 ≤ hsGramErr D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ hsGramDet D bβ μ β N (βt N (ξ N ω).ofLp) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ hsGramRand D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg h0, abs_of_nonneg (by positivity)]
  exact hsGramErr_le D bβ μ β N _ _

/-- `hsGramRand →P 0` from the weighted pilot errors: `δμ_j² W_j(β̃) →P 0` for every `j` and `δc² W_c(β̃) →P 0`
(the `μ̃`-part of step (d), via the crude bounds of step (b)). -/
theorem hsGramRand_tendsto {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hc : TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => hsGramRand D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) 0 := by
  have hsum : TendstoInProb P atTop (fun N ω => ∑ j, (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
    have : ∀ t : Finset (Fin (J + 1)), TendstoInProb P atTop (fun N ω => ∑ j ∈ t,
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using tendstoInProb_const (P := P) (l := atTop) (0 : ℝ)
      | insert j t hj ih =>
        simp only [Finset.sum_insert hj]
        simpa using (hμ j).add ih
    exact this Finset.univ
  have hS := ((tendstoInProb_const (P := P) (l := atTop) (2 * ((J : ℝ) + 1))).smul hsum).add
    ((tendstoInProb_const (P := P) (l := atTop) (2 : ℝ)).smul hc)
  simp only [smul_eq_mul, mul_zero, add_zero] at hS
  refine tendstoInProb_zero_of_le hS fun N ω => ?_
  have h0 : 0 ≤ hsGramRand D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle := hsGramRand_le D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp
  rw [abs_of_nonneg h0]
  refine hle.trans ((le_of_eq ?_).trans (le_abs_self _))
  ring

/-- **HS, Gram half, from the deterministic perturbation and the weighted pilot errors.** -/
theorem hcT_tendsto_of_pilot (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hdet : ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ b, |b - β| ≤ δ * |pilotRateH D N| →
      |hsGramDet D bβ μ β N b| < ε)
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hc : TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) :=
  hcT_tendsto_of_split R Mo A ξ βt hβ hdet (hsGramRand_tendsto ξ βt hμ hc)

end Microergodic.C5b
