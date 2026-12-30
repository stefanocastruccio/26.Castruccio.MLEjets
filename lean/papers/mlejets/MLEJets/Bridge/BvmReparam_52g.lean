import MLEJets.GaussianF

/-!
# Bernstein–von Mises under a local reparametrisation

`bvmLik_comp_of_parts`: if the log-likelihood ratio `Lₙ(u, η)` satisfies the hypotheses of `bvmLik_of_parts`
((d3) on balls uniformly in `η ∈ H₁`, the tail bound (d2) on `Uₙ`, the nuisance bound, eigenvalue bounds, `Zₙ`
bounded in probability), and `gₙ` is a change of local coordinates with `gₙ(0) = 0`, `gₙ → id` uniformly on balls,
`gₙ(Vₙ) ⊆ Uₙ` and `‖gₙ(v)‖ ≥ a‖v‖` on `Vₙ`, then the reparametrised log-likelihood `v ↦ Lₙ(gₙ(v), η)` satisfies
`BvMLik` on `Vₙ` with the **same** centring `Γₙ⁻¹Zₙ` and covariance `Γₙ⁻¹`.

Used for the noise variance: the noisy covariance data are parametrised by `σ_ε² = σ₀²exp(Δₙ,ε uₑ/σ₀²)`; the
paper's local parameter is `vₑ = Δₙ,ε⁻¹(σ_ε² - σ₀²)`, i.e. `uₑ = σ₀²log(1 + Δₙ,ε vₑ/σ₀²)/Δₙ,ε`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK
open scoped ENNReal

section Reparam

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [MeasurableSpace N]

/-- `|x ⬝ y| ≤ q‖x‖‖y‖` (sup norms). -/
lemma abs_dotProduct_le_card_norm_52g (x y : Fin q → ℝ) : |x ⬝ᵥ y| ≤ q * (‖x‖ * ‖y‖) := by
  simp only [dotProduct]
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin q, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm x i) (by simpa using norm_le_pi_norm y i)
          (abs_nonneg _) (norm_nonneg _)
    _ = q * (‖x‖ * ‖y‖) := by simp

/-- `|xᵀGy| ≤ q²B‖x‖‖y‖` when every entry of `G` is at most `B` in absolute value. -/
lemma abs_dotProduct_mulVec_le_entry_52g (G : Matrix (Fin q) (Fin q) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ i j, |G i j| ≤ B) (x y : Fin q → ℝ) : |x ⬝ᵥ G *ᵥ y| ≤ q * (q * B * ‖y‖) * ‖x‖ := by
  have hrow : ‖G *ᵥ y‖ ≤ q * B * ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    simp only [mulVec, dotProduct]
    calc |∑ j, G i j * y j| ≤ ∑ j, |G i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, B * ‖y‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hG i j) (by simpa using norm_le_pi_norm y j) (abs_nonneg _) hB
      _ = q * B * ‖y‖ := by simp; ring
  calc |x ⬝ᵥ G *ᵥ y| ≤ q * (‖x‖ * ‖G *ᵥ y‖) := abs_dotProduct_le_card_norm_52g _ _
    _ ≤ q * (‖x‖ * (q * B * ‖y‖)) := by gcongr
    _ = q * (q * B * ‖y‖) * ‖x‖ := by ring

/-- **Entry bound from a two-sided quadratic bound** (symmetric `Γ`, `0 ≤ c`): `|Γᵢⱼ| ≤ C`. -/
lemma abs_entry_le_of_quad_52g {Γ : Matrix (Fin q) (Fin q) ℝ} (hsymm : Γ.IsSymm) {c C : ℝ} (hc : 0 ≤ c)
    (hΓ : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x ∧ x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) (i j : Fin q) : |Γ i j| ≤ C := by
  classical
  set x : Fin q → ℝ := Pi.single i 1
  set y : Fin q → ℝ := Pi.single j 1
  have hxy : x ⬝ᵥ Γ *ᵥ y = Γ i j := by simp [x, y, mulVec_single]
  have hyx : y ⬝ᵥ Γ *ᵥ x = Γ i j := by
    simp only [x, y, mulVec_single]
    have := congrFun (congrFun hsymm i) j
    simp only [transpose_apply] at this
    simp [single_dotProduct, this]
  have hpol : (x + y) ⬝ᵥ Γ *ᵥ (x + y) - (x - y) ⬝ᵥ Γ *ᵥ (x - y) = 4 * Γ i j := by
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    rw [hxy, hyx]; ring
  have hnn : ∀ z : Fin q → ℝ, 0 ≤ z ⬝ᵥ z := fun z => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hsum : (x + y) ⬝ᵥ (x + y) + (x - y) ⬝ᵥ (x - y) = 4 := by
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    have h1 : x ⬝ᵥ x = 1 := by simp [x]
    have h2 : y ⬝ᵥ y = 1 := by simp [y]
    rw [h1, h2]; ring
  have a1 := hΓ (x + y)
  have a2 := hΓ (x - y)
  have b1 := hnn (x + y)
  have b2 := hnn (x - y)
  have l1 : 0 ≤ (x + y) ⬝ᵥ Γ *ᵥ (x + y) := le_trans (mul_nonneg hc b1) a1.1
  have l2 : 0 ≤ (x - y) ⬝ᵥ Γ *ᵥ (x - y) := le_trans (mul_nonneg hc b2) a2.1
  rw [abs_le]
  constructor <;> nlinarith [a1.2, a2.2, mul_le_mul_of_nonneg_left (le_refl C) b1]

/-- `|Qₙ(u) - Qₙ(v)|` for the quadratic criterion `Q(u) = u⬝z - ½uᵀΓu`, entries of `Γ` at most `B`. -/
lemma abs_quadCrit_sub_le_52g (Γ : Matrix (Fin q) (Fin q) ℝ) {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i j, |Γ i j| ≤ B)
    (z u v : Fin q → ℝ) :
    |AsymptoticStats.quadCrit Γ z u - AsymptoticStats.quadCrit Γ z v| ≤
      ‖u - v‖ * (q * ‖z‖ + q * (q * B * (‖u‖ + ‖v‖))) := by
  have e : AsymptoticStats.quadCrit Γ z u - AsymptoticStats.quadCrit Γ z v =
      (u - v) ⬝ᵥ z - (1 / 2) * ((u - v) ⬝ᵥ Γ *ᵥ u + v ⬝ᵥ Γ *ᵥ (u - v)) := by
    simp only [AsymptoticStats.quadCrit, sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
  rw [e]
  have h1 := abs_dotProduct_le_card_norm_52g (u - v) z
  have h2 := abs_dotProduct_mulVec_le_entry_52g Γ hB hG (u - v) u
  have h3 := abs_dotProduct_mulVec_le_entry_52g Γ hB hG v (u - v)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h3' : |v ⬝ᵥ Γ *ᵥ (u - v)| ≤ q * (q * B * ‖v‖) * ‖u - v‖ := by
    refine h3.trans (le_of_eq ?_); ring
  calc |(u - v) ⬝ᵥ z - 1 / 2 * ((u - v) ⬝ᵥ Γ *ᵥ u + v ⬝ᵥ Γ *ᵥ (u - v))|
      ≤ |(u - v) ⬝ᵥ z| + 1 / 2 * (|(u - v) ⬝ᵥ Γ *ᵥ u| + |v ⬝ᵥ Γ *ᵥ (u - v)|) := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ q * (‖u - v‖ * ‖z‖) + 1 / 2 * (q * (q * B * ‖u‖) * ‖u - v‖ + q * (q * B * ‖v‖) * ‖u - v‖) := by
        gcongr
    _ ≤ ‖u - v‖ * (q * ‖z‖ + q * (q * B * (‖u‖ + ‖v‖))) := by
        have : 0 ≤ q * (q * B * (‖u‖ + ‖v‖)) * ‖u - v‖ := by positivity
        nlinarith

variable {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
  {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U V : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}

/-- **Bernstein–von Mises after a local change of coordinates** (see the module docstring). -/
theorem bvmLik_comp_of_parts (g : ℕ → (Fin q → ℝ) → (Fin q → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖)
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    BvMLik P (fun n v η ω => L n (g n v) η ω) Z Γ V H₁ := by
  refine bvmLik_of_parts ?_ ?_ ?_ hc hsymm hΓ hZ
  · -- (d3)
    intro T ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    have he2 : (0 : ℝ≥0∞) < e / 2 := ENNReal.half_pos he.ne'
    obtain ⟨M, hM⟩ := hZ (e / 2) he2
    set B := |C|
    set Kc : ℝ := q * (|M| + 1) + q * (q * B * (2 * |T| + 1)) + 1 with hKc
    have hKpos : 0 < Kc := by positivity
    set δ := min 1 (ε / 2 / Kc) with hδ
    have hδpos : 0 < δ := lt_min one_pos (by positivity)
    have hA1 := (hd3 (|T| + 1) (ε / 2) (half_pos hε))
    have hA1' : ∀ᶠ n in atTop, P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ |T| + 1 ∧ ∃ η ∈ H₁,
        ε / 2 ≤ |L n u η ω - L n 0 η ω - AsymptoticStats.quadCrit (Γ n) (Z n ω) u|} ≤ e / 2 :=
      (ENNReal.tendsto_nhds_zero.1 hA1) _ he2
    filter_upwards [hA1', hM, hgc |T| δ hδpos, hsymm, hΓ] with n h1 h2 h3 h4 h5
    have hB : ∀ i j, |Γ n i j| ≤ B := fun i j =>
      (abs_entry_le_of_quad_52g h4 hc.le h5 i j).trans (le_abs_self C)
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      ((add_le_add h1 h2).trans_eq (ENNReal.add_halves e)))
    rintro ω ⟨v, hv, η, hη, hεv⟩
    by_cases hZω : M < |‖Z n ω‖|
    · exact Or.inr hZω
    left
    have hv' : ‖v‖ ≤ |T| := hv.trans (le_abs_self T)
    have hgv := h3 v hv'
    have hgn : ‖g n v‖ ≤ |T| + 1 := by
      calc ‖g n v‖ = ‖(g n v - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖g n v - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 1 + |T| := add_le_add (hgv.trans (min_le_left _ _)) hv'
        _ = |T| + 1 := by ring
    refine ⟨g n v, hgn, η, hη, ?_⟩
    have hZb : ‖Z n ω‖ ≤ |M| := by
      rw [not_lt, abs_of_nonneg (norm_nonneg _)] at hZω; exact hZω.trans (le_abs_self M)
    have hQ := abs_quadCrit_sub_le_52g (Γ n) (abs_nonneg C) hB (Z n ω) (g n v) v
    have hQ' : |AsymptoticStats.quadCrit (Γ n) (Z n ω) (g n v) - AsymptoticStats.quadCrit (Γ n) (Z n ω) v| ≤
        ε / 2 := by
      refine hQ.trans ?_
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hfac : q * ‖Z n ω‖ + q * (q * B * (‖g n v‖ + ‖v‖)) ≤ Kc := by
        rw [hKc]
        have : ‖g n v‖ + ‖v‖ ≤ 2 * |T| + 1 := by linarith
        have hB0 : 0 ≤ B := abs_nonneg C
        have i1 : q * ‖Z n ω‖ ≤ q * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith) hq
        have i2 : q * (q * B * (‖g n v‖ + ‖v‖)) ≤ q * (q * B * (2 * |T| + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hq
        linarith
      calc ‖g n v - v‖ * (q * ‖Z n ω‖ + q * (q * B * (‖g n v‖ + ‖v‖))) ≤ (ε / 2 / Kc) * Kc :=
            mul_le_mul (hgv.trans (min_le_right _ _)) hfac (by positivity) (by positivity)
        _ = ε / 2 := by field_simp
    have e1 := abs_sub_abs_le_abs_sub
      (L n (g n v) η ω - L n 0 η ω - AsymptoticStats.quadCrit (Γ n) (Z n ω) v)
      (AsymptoticStats.quadCrit (Γ n) (Z n ω) (g n v) - AsymptoticStats.quadCrit (Γ n) (Z n ω) v)
    have e2 : L n (g n v) η ω - L n 0 η ω - AsymptoticStats.quadCrit (Γ n) (Z n ω) v -
        (AsymptoticStats.quadCrit (Γ n) (Z n ω) (g n v) - AsymptoticStats.quadCrit (Γ n) (Z n ω) v) =
        L n (g n v) η ω - L n 0 η ω - AsymptoticStats.quadCrit (Γ n) (Z n ω) (g n v) := by ring
    rw [e2] at e1
    have : ε ≤ |L n (g n v) η ω - L n 0 η ω - AsymptoticStats.quadCrit (Γ n) (Z n ω) v| := by
      simpa only [hg0] using hεv
    linarith
  · -- (d2)
    obtain ⟨c', hc', h⟩ := hd2
    refine ⟨c' * a ^ 2, by positivity, fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h ε hε
    refine ⟨max T₀ 0 / a, ?_⟩
    filter_upwards [hT, hgV, hga] with n hn hV ha' 
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    intro hgood
    apply hω
    intro v hv hTv η hη
    have h1 : max T₀ 0 ≤ a * ‖v‖ := by
      rw [div_le_iff₀ ha] at hTv; linarith
    have h2 : T₀ ≤ ‖g n v‖ := (le_max_left _ _).trans (h1.trans (ha' v hv))
    have h3 := hgood (g n v) (hV v hv) h2 η hη
    have h4 : (a * ‖v‖) ^ 2 ≤ ‖g n v‖ ^ 2 := by
      have := ha' v hv
      have h0 : 0 ≤ a * ‖v‖ := by positivity
      nlinarith
    show L n (g n v) η ω ≤ -(c' * a ^ 2) * ‖v‖ ^ 2
    nlinarith
  · -- the nuisance bound
    intro ε hε
    obtain ⟨M, hM⟩ := hnuis ε hε
    exact ⟨M, hM.mono fun n hn => by simpa only [hg0] using hn⟩

end Reparam

end MLEJets.Bridge
