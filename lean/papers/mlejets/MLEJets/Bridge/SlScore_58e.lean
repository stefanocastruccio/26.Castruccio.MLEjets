import MLEJets.Bridge.PropSecondOrderPaper_58d

/-!
# Local Lipschitz bound of the score symbol, distance to the dual lattice

* `distH_neg_58e`, `distH_tri_58e`, `continuous_distH_58e`: elementary properties of `dist(·,Λ_h^*)` (`distH`);
* `score_lip_58e`: for `ω ∈ C_h`, `|ω| ≥ 1`, any `η` with `δ = dist(η-ω,Λ_h^*) ≤ |ω|/2`:
  `|s_J(ω) - s_J(η)| ≤ K(1+|ω|)^{-(γ_J+1)}δ` (`lem:fold`(3), gradient).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Christoffel GaussianLean.Skeleton MLEJets.SecondR58d
open scoped Real

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma latticePt_neg_58e (a : ℝ) (p : Fin d → ℤ) : latticePt d a (-p) = -latticePt d a p := by
  ext i; simp [latticePt]

lemma distH_neg_58e (h : ℝ) (x : E) : distH h (-x) = distH h x := by
  have key : ∀ y : E, distH h (-y) ≤ distH h y := fun y => le_ciInf fun p => by
    refine (distH_le h (-y) (-p)).trans (le_of_eq ?_)
    rw [latticePt_neg_58e, ← neg_add, norm_neg]
  refine le_antisymm (key x) ?_
  have := key (-x); rwa [neg_neg] at this

lemma continuous_distH_58e (h : ℝ) : Continuous fun x : E => distH h x := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := distH_le_add h x y
  have h2 := distH_le_add h y x
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- `|η| ≤ |ω| + dist(η-ω,Λ_h^*)` for `η ∈ C_h`. -/
lemma distH_tri_58e {h : ℝ} (hh : 0 < h) {ω η : E} (hη : η ∈ (Ch h : Set E)) : ‖η‖ ≤ ‖ω‖ + distH h (η - ω) := by
  have h1 := norm_le_distH_of_mem_Ch hh hη
  have h2 := distH_le_add h η (η - ω)
  rw [sub_sub_cancel] at h2
  linarith

lemma mEnv_le_distH_58e {h g : ℝ} (hg : 0 ≤ g) (x : E) :
    mEnv h g (WithLp.ofLp x) ≤ (max 1 √d) ^ g * (1 + distH h x) ^ (-g) := by
  have hK : 1 ≤ max 1 √(d : ℝ) := le_max_left _ _
  have hD := distH_le_infDist h x
  have hI := Metric.infDist_nonneg (x := WithLp.ofLp x) (s := dualLattice (d := d) h)
  have hH := distH_nonneg h x
  have h1 : (1 + distH h x) / max 1 √d ≤ 1 + Metric.infDist (WithLp.ofLp x) (dualLattice (d := d) h) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold mEnv
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ max 1 √(d : ℝ)), div_inv_eq_mul, mul_comm]

variable {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}

/-- The score is `Λ_h^*`-periodic. -/
lemma score_per_58e (h : ℝ) (θ : P3Vec q) (J : Fin q) (x : E) (p : Fin d → ℤ) :
    scoreS_58d h f θ J (x + latticePt d (2 * π / h) p) = scoreS_58d h f θ J x := by
  have e : WithLp.ofLp (x + latticePt d (2 * π / h) p) = WithLp.ofLp x + (2 * π / h) • intVec p := by
    rw [WithLp.ofLp_add, ofLp_latticePt]
  simp only [scoreS_58d, foldE, e, foldSum_periodic]

/-- **The gradient of the score**, `|∇s_J| ≤ K(1+dist(·,Λ_h^*))^{-(γ_J+1)}`. -/
theorem score_grad_58e (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ x : E, ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin d → ℝ => foldSum h (dJ_58d f θ J) y / foldSum h (f θ) y) L (WithLp.ofLp x) ∧
      ‖L‖ ≤ K * (1 + distH h x) ^ (-(γ J + 1)) := by
  obtain ⟨C', hC', hp⟩ := pc_symb_a_56a H
  have hγ := (H.order J).1
  refine ⟨(C' + C' * C') * (max 1 √d) ^ (γ J + 1), by positivity, fun h hh hh1 x => ?_⟩
  obtain ⟨⟨hF, -, -⟩, h2, -, h4, D₂, hD₂, hD₂'⟩ := hp θ hθ θ hθ h hh hh1 (WithLp.ofLp x)
  obtain ⟨D₁, hD₁, hD₁'⟩ := h4 J
  have hG := (h2 J).2
  set y := WithLp.ofLp x
  set F := foldSum h (f θ) y
  set G := foldSum h (dJ_58d f θ J) y
  have hG' : |G| ≤ C' * mEnv h (γ J) y * F := hG
  have hm1 := mEnv_nonneg h 1 y
  have hmJ := mEnv_nonneg h (γ J) y
  have hmm : mEnv h (γ J) y * mEnv h 1 y = mEnv h (γ J + 1) y := by
    unfold mEnv
    rw [← Real.rpow_add (by linarith [Metric.infDist_nonneg (x := y) (s := dualLattice (d := d) h)])]; congr 1; ring
  have hD₁2 : HasFDerivAt (foldSum h (dJ_58d f θ J)) D₁ y := hD₁
  obtain ⟨hd, hb⟩ := GaussianLean.hasFDerivAt_div_relBound (a := C' * mEnv h (γ J) y) (b := mEnv h 1 y) (b' := C' * mEnv h 1 y)
    hD₁2 hD₂ hF hG' (by rw [mul_assoc C']; exact hD₁') hD₂'
  refine ⟨_, hd, hb.trans (show _ ≤ _ from ?_)⟩
  refine le_trans (le_of_eq ?_) (show (C' + C' * C') * mEnv h (γ J + 1) y ≤ _ from ?_)
  · rw [← hmm]; ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mEnv_le_distH_58e (by linarith) x) (by positivity)

/-- **Local Lipschitz bound of the score.** -/
theorem score_lip_58e (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), 1 ≤ ‖ω‖ → ∀ η : E, distH h (η - ω) ≤ ‖ω‖ / 2 →
      |scoreS_58d h f θ J ω - scoreS_58d h f θ J η| ≤ K * (1 + ‖ω‖) ^ (-(γ J + 1)) * distH h (η - ω) := by
  obtain ⟨K, hK, hg⟩ := score_grad_58e H hθ J
  have hγ := (H.order J).1
  refine ⟨K * 4 ^ (γ J + 1), by positivity, fun h hh hh1 ω hω hω1 η hη => ?_⟩
  set K' := K * 4 ^ (γ J + 1) * (1 + ‖ω‖) ^ (-(γ J + 1))
  have hK' : 0 ≤ K' := by positivity
  -- one translate
  have key : ∀ p : Fin d → ℤ, ‖η - ω + latticePt d (2 * π / h) p‖ ≤ 3 / 4 * ‖ω‖ →
      |scoreS_58d h f θ J ω - scoreS_58d h f θ J η| ≤ K' * ‖η - ω + latticePt d (2 * π / h) p‖ := by
    intro p hp
    set ξ := η - ω + latticePt d (2 * π / h) p
    have hη' : scoreS_58d h f θ J η = scoreS_58d h f θ J (ω + ξ) := by
      rw [show ω + ξ = η + latticePt d (2 * π / h) p by simp only [ξ]; abel, score_per_58e]
    rw [hη', abs_sub_comm]
    set S : (Fin d → ℝ) → ℝ := fun y => foldSum h (dJ_58d f θ J) y / foldSum h (f θ) y
    set x0 := WithLp.ofLp ω
    set ξ0 := WithLp.ofLp ξ
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt S L (x0 + t • ξ0) ∧ ‖L‖ ≤ K' := by
      intro t ht
      obtain ⟨L, hL, hLb⟩ := hg h hh hh1 (ω + t • ξ)
      refine ⟨L, by simpa [x0, ξ0, WithLp.ofLp_add, WithLp.ofLp_smul] using hL, hLb.trans ?_⟩
      have h1 := norm_le_distH_of_mem_Ch hh hω
      have h2 := distH_le_add h ω (ω + t • ξ)
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h2
      have h3 : t * ‖ξ‖ ≤ 3 / 4 * ‖ω‖ := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hp
      have h4 : (1 + ‖ω‖) / 4 ≤ 1 + distH h (ω + t • ξ) := by linarith
      simp only [K']
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans (le_of_eq ?_)
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
    choose! L hL hLb using hpath
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => S (x0 + t • ξ0)) (L t ξ0) (Icc 0 1) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => x0 + t • ξ0) ξ0 t := by
        simpa using ((hasDerivAt_id t).smul_const ξ0).const_add x0
      exact ((hL t ht).comp_hasDerivAt t h1).hasDerivWithinAt
    have h5 := norm_image_sub_le_of_norm_deriv_le_segment_01' hder (C := K' * ‖ξ‖) (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      refine ((L t).le_opNorm ξ0).trans (mul_le_mul (hLb t ht') ?_ (norm_nonneg _) hK')
      exact ((ofLpCLM (d := d)).le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _) norm_ofLpCLM_le))
    simp only [one_smul, zero_smul, add_zero, Real.norm_eq_abs] at h5
    exact h5
  -- infimum over the translates
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set e := min (‖ω‖ / 4) (ε / (K' + 1))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show distH h (η - ω) < distH h (η - ω) + e by linarith)
  have h1 := key p (by linarith [min_le_left (‖ω‖ / 4) (ε / (K' + 1))])
  refine h1.trans ((mul_le_mul_of_nonneg_left hp.le hK').trans ?_)
  have h2 : K' * e ≤ ε := by
    calc K' * e ≤ (K' + 1) * (ε / (K' + 1)) := mul_le_mul (by linarith) (min_le_right _ _) he.le (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [mul_add]; linarith

end MLEJets.Bridge
#print axioms MLEJets.Bridge.score_lip_58e
