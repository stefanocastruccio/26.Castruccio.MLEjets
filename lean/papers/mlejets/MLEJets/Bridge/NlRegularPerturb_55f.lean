import MLEJets.Bridge.ConstrW_55f
import MLEJets.Bridge.Constr4Weights_51m

/-!
# `ass:nlregular` is stable under small perturbations of the locations

Paper: `supp/part2.tex`, `ass:nlregular` (locations "counted with multiplicity").

* **`nlRegularAt_perturb_55f`**: if `NlRegularAt m t n' r c₁ C₁ K₁` then every `t'` close to `t` satisfies
  `NlRegularAt m t' n' (2r) c₁' C₁' K₁`, with `c₁', C₁'` depending only on `d, m, c₁, C₁`;
* `mem_closure_injective_55f`: the injective location vectors near `t`;
* **`mem_closure_lprAt_55f`**: a regular design, repeated locations allowed, is a limit of designs with distinct
  locations carrying the weights of `lem:nllpr` with the same constants.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `P(2⁻¹y) = D P(y)`, `D = diag(2^{-|α|})`. -/
lemma mono_half_55f {m : ℕ} (α : MultiIdx d m) (y : E) :
    mono α ((2 : ℝ)⁻¹ • y) = (2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ)) * mono α y := by
  simp only [mono, monoN, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- `wᵀ(∑_{j∈S}φ_jφ_jᵀ)w = ∑_{j∈S}(φ_j·w)²`. -/
lemma quad_gramMat_55f {J ι : Type*} [Fintype ι] [DecidableEq ι] (φ : J → ι → ℝ) (S : Finset J) (w : ι → ℝ) :
    w ⬝ᵥ (gramMat φ S *ᵥ w) = ∑ j ∈ S, (φ j ⬝ᵥ w) ^ 2 := dotProduct_gramMat_mulVec φ S w

/-- Constant of the smallest eigenvalue after perturbation. -/
def pertC_55f (d m : ℕ) (c₁ C₁ : ℝ) : ℝ :=
  min (c₁ / 2 ^ d) (c₁ / (C₁ * 6 ^ d) * (c₁ / 4 * ((2 : ℝ)⁻¹ ^ m) ^ 2))

theorem pertC_pos_55f {m : ℕ} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) : 0 < pertC_55f d m c₁ C₁ :=
  lt_min (by positivity) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Stability of `ass:nlregular`** under small perturbations of the locations (radius `r` replaced by `2r`). -/
theorem nlRegularAt_perturb_55f {m N : ℕ} {t : Fin N → E} {n' r c₁ C₁ : ℝ} {K₁ : Set E} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (h : NlRegularAt m t n' r c₁ C₁ K₁) :
    ∀ᶠ t' in 𝓝 t, NlRegularAt m t' n' (2 * r) (pertC_55f d m c₁ C₁) (C₁ * 3 ^ d) K₁ := by
  obtain ⟨hn, hr, hlo, hgram, hup⟩ := h
  set Dm : ℝ := (Fintype.card (MultiIdx d m) : ℝ) with hDm
  have hDm0 : 0 ≤ Dm := Nat.cast_nonneg _
  -- uniform continuity of the features on `B(0,2)`
  set ε : ℝ := Real.sqrt (c₁ / (4 * (Dm + 1))) with hεd
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 * Dm ≤ c₁ / 4 := by
    rw [hεd, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hctg : Continuous (monoVec d m) := continuous_pi fun α => continuous_mono α
  have huc := (isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous hctg.continuousOn
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hδ : 0 < min r (r * η) := by positivity
  filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht'
  have hd' : ∀ j, dist (t' j) (t j) < min r (r * η) := fun j =>
    (dist_le_pi_dist t' t j).trans_lt (Metric.mem_ball.1 ht')
  have hd1 : ∀ j, dist (t' j) (t j) ≤ r := fun j => (hd' j).le.trans (min_le_left _ _)
  have hr2 : 0 < 2 * r := by linarith
  have hsub : ∀ x, ballIdx t r x ⊆ ballIdx t' (2 * r) x := fun x j hj => by
    rw [mem_ballIdx] at hj ⊢
    linarith [dist_triangle (t' j) (t j) x, hd1 j]
  have hupper : ∀ x ∈ K₁, ∀ y, dist y x ≤ 2 * r → ∀ ϱ, 2 * r ≤ ϱ →
      ((ballIdx t' ϱ y).card : ℝ) ≤ C₁ * n' * (3 * ϱ) ^ d := by
    intro x hx y hy ϱ hϱ
    refine le_trans ?_ (hup x ⟨x, hx, by rw [dist_self]; exact hr.le⟩ (3 * ϱ) (by linarith))
    exact_mod_cast Finset.card_le_card fun j hj => by
      rw [mem_ballIdx] at hj ⊢
      have h1 := dist_triangle (t j) (t' j) x
      have h2 := dist_triangle (t' j) y x
      have h3 := dist_comm (t j) (t' j)
      linarith [hd1 j]
  refine ⟨hn, hr2, fun x hx => ?_, fun x hx w => ?_, ?_⟩
  · have h1 : ((ballIdx t r x).card : ℝ) ≤ (ballIdx t' (2 * r) x).card := by
      exact_mod_cast Finset.card_le_card (hsub x)
    refine le_trans ?_ ((hlo x hx).trans h1)
    have h2 : pertC_55f d m c₁ C₁ ≤ c₁ / 2 ^ d := min_le_left _ _
    calc pertC_55f d m c₁ C₁ * n' * (2 * r) ^ d ≤ c₁ / 2 ^ d * n' * (2 * r) ^ d := by gcongr
      _ = c₁ * n' * r ^ d := by rw [mul_pow]; field_simp
  · set S := ballIdx t r x
    set S' := ballIdx t' (2 * r) x
    have hN0 : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) (hlo x hx)
    have hNN : (S.card : ℝ) ≤ S'.card := by exact_mod_cast Finset.card_le_card (hsub x)
    have hN'0 : (0 : ℝ) < S'.card := hN0.trans_le hNN
    have hN' : (S'.card : ℝ) ≤ C₁ * n' * (6 * r) ^ d := by
      have := hupper x hx x (by rw [dist_self]; positivity) (2 * r) le_rfl
      rwa [show 3 * (2 * r) = 6 * r by ring] at this
    have hratio : c₁ / (C₁ * 6 ^ d) ≤ (S'.card : ℝ)⁻¹ * S.card := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hN'0]
      calc c₁ * (S'.card : ℝ) ≤ c₁ * (C₁ * n' * (6 * r) ^ d) := by gcongr
        _ = (c₁ * n' * r ^ d) * (C₁ * 6 ^ d) := by rw [mul_pow]; ring
        _ ≤ S.card * (C₁ * 6 ^ d) := by gcongr; exact hlo x hx
    -- the rescaled coefficient vector
    set v : MultiIdx d m → ℝ := fun α => (2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ)) * w α with hv
    have hvw : ((2 : ℝ)⁻¹ ^ m) ^ 2 * (w ⬝ᵥ w) ≤ v ⬝ᵥ v := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      have h1 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) α.2
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      calc ((2 : ℝ)⁻¹ ^ m) ^ 2 * (w α * w α) ≤ ((2 : ℝ)⁻¹ ^ (∑ i, (α.1 i : ℕ))) ^ 2 * (w α * w α) :=
            mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
        _ = v α * v α := by simp only [hv]; ring
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hφ : ∀ j, scaledFeat d m t' (2 * r) x j ⬝ᵥ w = monoVec d m (r⁻¹ • (t' j - x)) ⬝ᵥ v := fun j => by
      simp only [scaledFeat, dotProduct, monoVec]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_inv, mul_smul, mono_half_55f]
      simp only [hv]; ring
    have hclose : ∀ j ∈ S, (scaledFeat d m t r x j ⬝ᵥ v - monoVec d m (r⁻¹ • (t' j - x)) ⬝ᵥ v) ^ 2 ≤
        c₁ / 4 * (v ⬝ᵥ v) := by
      intro j hj
      rw [mem_ballIdx, dist_eq_norm] at hj
      have ha : ‖r⁻¹ • (t j - x)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr]; linarith
      have hb : dist (r⁻¹ • (t j - x)) (r⁻¹ • (t' j - x)) = r⁻¹ * dist (t' j) (t j) := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), sub_sub_sub_cancel_right,
          ← dist_eq_norm, dist_comm]
      have hb1 : r⁻¹ * dist (t' j) (t j) ≤ 1 := by rw [inv_mul_le_iff₀ hr]; linarith [hd1 j]
      have hb2 : r⁻¹ * dist (t' j) (t j) < η := by
        rw [inv_mul_lt_iff₀ hr]; exact (hd' j).trans_le (min_le_right _ _)
      have hin : r⁻¹ • (t' j - x) ∈ Metric.closedBall (0 : E) 2 := by
        rw [Metric.mem_closedBall]
        have := dist_triangle (r⁻¹ • (t' j - x)) (r⁻¹ • (t j - x)) 0
        have h3 := dist_comm (r⁻¹ • (t' j - x)) (r⁻¹ • (t j - x))
        rw [dist_zero_right (r⁻¹ • (t j - x))] at this
        linarith
      have hd2 := hηu _ (mem_closedBall_zero_iff.2 (by linarith : ‖r⁻¹ • (t j - x)‖ ≤ 2)) _ hin (by rw [hb]; exact hb2)
      have hcoord : ∀ α, (mono α (r⁻¹ • (t j - x)) - mono α (r⁻¹ • (t' j - x))) ^ 2 ≤ ε ^ 2 := fun α => by
        have h3 := (dist_le_pi_dist (monoVec d m (r⁻¹ • (t j - x))) (monoVec d m (r⁻¹ • (t' j - x))) α).trans hd2.le
        rw [Real.dist_eq] at h3
        have : |mono α (r⁻¹ • (t j - x)) - mono α (r⁻¹ • (t' j - x))| ≤ ε := h3
        exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
      rw [← sub_dotProduct]
      calc ((scaledFeat d m t r x j - monoVec d m (r⁻¹ • (t' j - x))) ⬝ᵥ v) ^ 2
          ≤ (∑ α, (scaledFeat d m t r x j - monoVec d m (r⁻¹ • (t' j - x))) α ^ 2) * ∑ α, v α ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (∑ _α : MultiIdx d m, ε ^ 2) * ∑ α, v α ^ 2 := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => hcoord α)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ε ^ 2 * Dm * (v ⬝ᵥ v) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [dotProduct, ← sq, hDm]; ring
        _ ≤ c₁ / 4 * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hε2 hvv
    -- the original Gram bound at `v`
    have hG : c₁ * (v ⬝ᵥ v) * S.card ≤ ∑ j ∈ S, (scaledFeat d m t r x j ⬝ᵥ v) ^ 2 := by
      have := hgram x hx v
      rw [quad_gramMat_55f, inv_mul_eq_div, le_div_iff₀ hN0] at this
      exact this
    have hsum : c₁ / 4 * (v ⬝ᵥ v) * S.card ≤ ∑ j ∈ S', (scaledFeat d m t' (2 * r) x j ⬝ᵥ w) ^ 2 := by
      have h1 : ∑ j ∈ S, ((1 / 2 : ℝ) * (scaledFeat d m t r x j ⬝ᵥ v) ^ 2 - c₁ / 4 * (v ⬝ᵥ v)) ≤
          ∑ j ∈ S, (scaledFeat d m t' (2 * r) x j ⬝ᵥ w) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := hclose j hj
        rw [hφ j]
        nlinarith [sq_nonneg (scaledFeat d m t r x j ⬝ᵥ v - 2 * (monoVec d m (r⁻¹ • (t' j - x)) ⬝ᵥ v))]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ j ∈ S, (scaledFeat d m t' (2 * r) x j ⬝ᵥ w) ^ 2 ≤ ∑ j ∈ S', (scaledFeat d m t' (2 * r) x j ⬝ᵥ w) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub x) fun _ _ _ => sq_nonneg _
      linarith
    rw [quad_gramMat_55f]
    have hww : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hA : 0 ≤ c₁ / 4 * (((2 : ℝ)⁻¹ ^ m) ^ 2 * (w ⬝ᵥ w)) := by positivity
    calc pertC_55f d m c₁ C₁ * (w ⬝ᵥ w)
        ≤ c₁ / (C₁ * 6 ^ d) * (c₁ / 4 * ((2 : ℝ)⁻¹ ^ m) ^ 2) * (w ⬝ᵥ w) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hww
      _ = c₁ / (C₁ * 6 ^ d) * (c₁ / 4 * (((2 : ℝ)⁻¹ ^ m) ^ 2 * (w ⬝ᵥ w))) := by ring
      _ ≤ (S'.card : ℝ)⁻¹ * S.card * (c₁ / 4 * (((2 : ℝ)⁻¹ ^ m) ^ 2 * (w ⬝ᵥ w))) :=
          mul_le_mul_of_nonneg_right hratio hA
      _ ≤ (S'.card : ℝ)⁻¹ * S.card * (c₁ / 4 * (v ⬝ᵥ v)) := by gcongr
      _ = (S'.card : ℝ)⁻¹ * (c₁ / 4 * (v ⬝ᵥ v) * S.card) := by ring
      _ ≤ _ := by gcongr
  · rintro y ⟨x, hx, hy⟩ ϱ hϱ
    refine (hupper x hx y hy ϱ hϱ).trans (le_of_eq ?_)
    rw [mul_pow]; ring

/-- Every location vector is a limit of injective ones, along `t + s(j·v)_j`, `s → 0⁺`. -/
theorem exists_injective_path_55f (hd : 1 ≤ d) {N : ℕ} (t : Fin N → E) :
    ∃ p : ℝ → Fin N → E, Tendsto p (𝓝[>] 0) (𝓝 t) ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective (p s) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun s j => t j + s • ((j : ℕ) : ℝ) • v, ?_, ?_⟩
  · have hc : Continuous fun s : ℝ => fun j : Fin N => t j + s • ((j : ℕ) : ℝ) • v := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  · have hpair : ∀ i j : Fin N, i ≠ j → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        t i + s • ((i : ℕ) : ℝ) • v ≠ t j + s • ((j : ℕ) : ℝ) • v := by
      intro i j hij
      have hij' : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h => hij (Fin.ext h)
      by_cases hex : ∃ s₀ : ℝ, 0 < s₀ ∧ t i + s₀ • ((i : ℕ) : ℝ) • v = t j + s₀ • ((j : ℕ) : ℝ) • v
      · obtain ⟨s₀, hs₀, he⟩ := hex
        filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs hc
        have h1 : ((s₀ - s) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) • v = 0 := by
          have h2 : t i - t j = s₀ • ((j : ℕ) : ℝ) • v - s₀ • ((i : ℕ) : ℝ) • v := by
            rw [sub_eq_sub_iff_add_eq_add, he]; abel
          have h3 : t i - t j = s • ((j : ℕ) : ℝ) • v - s • ((i : ℕ) : ℝ) • v := by
            rw [sub_eq_sub_iff_add_eq_add, hc]; abel
          have h4 := h2.symm.trans h3
          have h5 : ((s₀ - s) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) • v =
              (s • ((j : ℕ) : ℝ) • v - s • ((i : ℕ) : ℝ) • v) - (s₀ • ((j : ℕ) : ℝ) • v - s₀ • ((i : ℕ) : ℝ) • v) := by
            module
          rw [h5, h4, sub_self]
        rcases smul_eq_zero.1 h1 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h3 | h3
          · linarith [hs.2]
          · exact hij' h3
        · exact hv h2
      · filter_upwards [self_mem_nhdsWithin] with s hs hc
        exact hex ⟨s, hs, hc⟩
    have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j : Fin N, i ≠ j →
        t i + s • ((i : ℕ) : ℝ) • v ≠ t j + s • ((j : ℕ) : ℝ) • v := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun s h => absurd hij h
      · filter_upwards [hpair i j hij] with s hs _ using hs
    filter_upwards [hall] with s hs i j hij
    by_contra hne
    exact hs i j hne hij

/-- **A regular design is a limit of designs with distinct locations carrying weights** (`lem:nllpr` at radius `2r`),
with constants depending only on `d, m, c₁, C₁`. -/
theorem mem_closure_lprAt_55f (hd : 1 ≤ d) {m N : ℕ} {t : Fin N → E} {r c₁ C₁ : ℝ} {K₁ : Set E}
    (hK₁ : MeasurableSet K₁) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (h : NlRegularAt m t (N : ℝ) r c₁ C₁ K₁) :
    t ∈ closure {x' : Fin N → E | LprAt_55f m K₁ (2 * r) (nllprCW d m (pertC_55f d m c₁ C₁) (C₁ * 3 ^ d))
      (nllprKappa d m (pertC_55f d m c₁ C₁) / N) x'} := by
  obtain ⟨p, hp, hpi⟩ := exists_injective_path_55f hd t
  refine mem_closure_of_tendsto hp ?_
  filter_upwards [hpi, hp.eventually (nlRegularAt_perturb_55f hc₁ hC₁ h)] with s hs hreg
  exact ⟨N, id, _, Function.injective_id, hs, isLPRWeights_nllpr m (p s) hreg.1 hreg.2.1 (pertC_pos_55f hc₁ hC₁) K₁
    hK₁ hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2⟩

/-- The regular design itself carries weights at radius `2r` with the same constants (repeated locations allowed). -/
theorem isLPRWeights_two_55f {m N : ℕ} {t : Fin N → E} {r c₁ C₁ : ℝ} {K₁ : Set E}
    (hK₁ : MeasurableSet K₁) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (h : NlRegularAt m t (N : ℝ) r c₁ C₁ K₁) :
    ∃ u : Fin N → E → ℝ, IsLPRWeights t u K₁ (2 * r) (nllprCW d m (pertC_55f d m c₁ C₁) (C₁ * 3 ^ d))
      (nllprKappa d m (pertC_55f d m c₁ C₁) / N) m := by
  have hreg := (nlRegularAt_perturb_55f hc₁ hC₁ h).self_of_nhds
  exact ⟨_, isLPRWeights_nllpr m t hreg.1 hreg.2.1 (pertC_pos_55f hc₁ hC₁) K₁ hK₁ hreg.2.2.1 hreg.2.2.2.1
    hreg.2.2.2.2⟩

end MLEJets.Part1Lower
