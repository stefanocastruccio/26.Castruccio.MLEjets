import MLEJets.Bridge.GridCentNuisLocalise_51h
import MLEJets.Bridge.P1OneStepMeas

/-!
# Existence of a maximiser of the true likelihood over a compact box `× H₁`

For `centNuis_jointbeta_unclipped_51h` (localisation of thm:jointbeta to the paper's box) one of the two remaining
inputs is the existence of a maximiser of the true likelihood over `Θ × H₁` for the small box `Θ`. Here it is proved
for any compact `Θ ⊆ U` and any closed nonempty `H₁ ⊆ H`:

* `continuous_centMap`, `isCompact_centU`: the local-coordinate image `centU Θ` of a compact `Θ` is compact;
* `centNuisSigC` (the covariance of the folded density `f_{A_h(ϑ₀^c+Δₙu),η}`, no clipping) and
  `centNuisSigC_continuousOn`: continuity in `(u,η)` on `centU Θ × H₁` (dominated convergence; the bound
  `f_{ϑ,η} ≤ e^{C_N D}C(1+|ω|)^{-2β_m}` uniform over `U × H` from Assumption H(i) and K(i) at `η₀`);
* `centNuisCovU_Sig_eq_C`: on `centU Θ × H₁` the covariance of `centNuisCovU` is `centNuisSigC`;
* **`exists_isMax_likU`**, **`exists_isMax_lremlU`**, **`exists_isMax_lprU`**: maximisers of the true likelihood, of
  the true REML criterion and of the true profile criterion (`Lpr = LA + Dpr`) over `centU Θ × H₁` exist at every
  stage and data point (`continuousOn_log_mvGaussianPDFReal`, `log_mvG_div_eq`);
* **`centNuis_jointbeta{,_reml,_prof}_unclipped_cons_51h`**: `centNuis_jointbeta{,_reml,_prof}_unclipped_51h`
  without the existence input, so that the only remaining input for the paper's box is **consistency**.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma continuous_centMap (x₀ : Jet p) (hn : ℝ) (Δ : Fin (p + 2) → ℝ) : Continuous (centMap x₀ hn Δ) := by
  unfold centMap
  refine (continuous_cent _ _).comp (continuous_const.add ?_)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b =>
    continuous_const.mul ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _)))

lemma centMap_apply_coord (x₀ : Jet p) (hn : ℝ) (Δ : Fin (p + 2) → ℝ) (u : P3Vec (p + 2)) (b : Fin (p + 2)) :
    (ofJet x₀ + WithLp.toLp 2 (fun b => Δ b * WithLp.ofLp u b) : P3Vec (p + 2)) b = ofJet x₀ b + Δ b * u b := by
  simp

/-- **`centU Θ` is compact** for compact `Θ` (closed: preimage of a closed set; bounded: each coordinate is
controlled by the corresponding raw coordinate, `τ` through `τ + 2(β-β₀)log(1/h)`). -/
lemma isCompact_centU {x₀ : Jet p} {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (h : ℕ → ℝ)
    {Δ : ℕ → Fin (p + 2) → ℝ} (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) : IsCompact (centU x₀ Θ h Δ n) := by
  rw [centU_eq]
  refine Metric.isCompact_of_isClosed_isBounded (hΘc.isClosed.preimage (continuous_centMap _ _ _)) ?_
  obtain ⟨R, hR⟩ := (hΘc.isBounded.subset_closedBall x₀)
  set Lg := |Real.log (1 / h n)|
  set M := (R + 2 * R * Lg + R) * ∑ b, (Δ n b)⁻¹ with hMdef
  have hR0 : ∀ x ∈ Θ, dist x x₀ ≤ R := fun x hx => hR hx
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ _b : Fin (p + 2), M ^ 2), fun u hu => ?_⟩
  set x := centMap x₀ (h n) (Δ n) u
  have hx : dist x x₀ ≤ R := hR0 x hu
  set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b)
  have hv : ∀ b, v b = ofJet x₀ b + Δ n b * u b := fun b => centMap_apply_coord x₀ (h n) (Δ n) u b
  have hR00 : 0 ≤ R := le_trans dist_nonneg hx
  -- coordinate distances
  have d1 : |x.1 - x₀.1| ≤ R := by
    have := (Prod.dist_eq (x := x) (y := x₀)) ▸ hx
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans this
  have d2 : dist x.2 x₀.2 ≤ R := by
    have := (Prod.dist_eq (x := x) (y := x₀)) ▸ hx
    exact (le_max_right _ _).trans this
  have dβ : |x.2.2 - x₀.2.2| ≤ R := by
    have := (Prod.dist_eq (x := x.2) (y := x₀.2)) ▸ d2
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans this
  have dθ : ∀ j, |x.2.1 j - x₀.2.1 j| ≤ R := by
    intro j
    have := (Prod.dist_eq (x := x.2) (y := x₀.2)) ▸ d2
    rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ j).trans ((le_max_left _ _).trans this)
  -- coordinates of `u`
  have uβ : |Δ n (iBeta p) * u (iBeta p)| ≤ R := by
    have e : x.2.2 = v (iBeta p) := cent_beta _ _ _
    rw [hv, ofJet_beta] at e
    have : Δ n (iBeta p) * u (iBeta p) = x.2.2 - x₀.2.2 := by rw [e]; ring
    rw [this]; exact dβ
  have uθ : ∀ j, |Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j))| ≤ R := by
    intro j
    have e : x.2.1 j = v (Fin.succ (Fin.castSucc j)) := cent_theta _ _ _ j
    rw [hv, ofJet_theta] at e
    have : Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j)) = x.2.1 j - x₀.2.1 j := by rw [e]; ring
    rw [this]; exact dθ j
  have uτ : |Δ n 0 * u 0| ≤ R + 2 * R * Lg := by
    have e : x.1 = v 0 + 2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n) := cent_tau _ _ _
    rw [hv, hv, ofJet_tau, ofJet_beta] at e
    have : Δ n 0 * u 0 = (x.1 - x₀.1) - 2 * (Δ n (iBeta p) * u (iBeta p)) * Real.log (1 / h n) := by
      rw [e]; ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add d1 ?_)
    rw [abs_mul, abs_mul, abs_two]
    have hL := abs_nonneg (Real.log (1 / h n))
    nlinarith
  have hcoord : ∀ a, |Δ n a * u a| ≤ R + 2 * R * Lg + R := by
    have hL : 0 ≤ 2 * R * Lg := by positivity
    intro a
    induction a using Fin.cases with
    | zero => linarith
    | succ b =>
      induction b using Fin.lastCases with
      | last => have := uβ; simp only [iBeta] at this; linarith
      | cast j => linarith [uθ j]
  have hua : ∀ a, |u a| ≤ M := by
    intro a
    have hΔa := hΔ n a
    have h1 : |u a| = |Δ n a * u a| * (Δ n a)⁻¹ := by
      rw [abs_mul, abs_of_pos hΔa]; field_simp
    have hS : (Δ n a)⁻¹ ≤ ∑ b, (Δ n b)⁻¹ :=
      Finset.single_le_sum (f := fun b => (Δ n b)⁻¹) (fun b _ => (inv_pos.2 (hΔ n b)).le) (Finset.mem_univ a)
    rw [h1, hMdef]
    exact mul_le_mul (hcoord a) hS (inv_pos.2 hΔa).le (by positivity)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  have := hua a
  have h0 := abs_nonneg (u a)
  nlinarith [sq_abs (u a)]

/-- Continuity of `b ↦ log φ_{S(b)}(y)` on a set where `S` is continuous and positive definite. -/
lemma continuousOn_log_mvGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [TopologicalSpace X]
    {S : X → Matrix ι ι ℝ} {K : Set X} (hS : ContinuousOn S K) (hpd : ∀ b ∈ K, (S b).PosDef)
    (y : EuclideanSpace ℝ ι) :
    ContinuousOn (fun b => Real.log (GaussianLean.Density.mvGaussianPDFReal (S b) y)) K := by
  have hdet : ContinuousOn (fun b => (S b).det) K := (continuous_id.matrix_det).comp_continuousOn hS
  have hdet0 : ∀ b ∈ K, 0 < (S b).det := fun b hb => (hpd b hb).det_pos
  have hinv : ContinuousOn (fun b => (S b)⁻¹) K := by
    intro b hb
    have h1 : ContinuousAt Inv.inv (S b) := continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet0 b hb).ne')
    exact h1.comp_continuousWithinAt (hS b hb)
  have hq : ContinuousOn (fun b => y.ofLp ⬝ᵥ (S b)⁻¹ *ᵥ y.ofLp) K := by
    have hc : Continuous fun A : Matrix ι ι ℝ => y.ofLp ⬝ᵥ A *ᵥ y.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact hc.comp_continuousOn hinv
  have hpos : ∀ b ∈ K, 0 < GaussianLean.Density.mvGaussianPDFReal (S b) y := by
    intro b hb
    unfold GaussianLean.Density.mvGaussianPDFReal
    have := hdet0 b hb
    positivity
  refine ContinuousOn.log ?_ fun b hb => (hpos b hb).ne'
  unfold GaussianLean.Density.mvGaussianPDFReal
  refine (continuousOn_const.mul (hdet.rpow_const fun b hb => Or.inl (hdet0 b hb).ne')).mul ?_
  exact (hq.neg.div_const 2).rexp

section existsMax

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- One power bound for the true densities, uniform over `U × H`: `e^{L_η(x,ξ)} ≤ B(1+|ξ|)^{-s}`, `s > d`
(K(i) at `η₀` and Assumption H(i)). -/
lemma AssHS.expL_unif_bound (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hx₀ : x₀ ∈ U)
    (hK0 : centAssKi (L η0) U γ) :
    ∃ B s : ℝ, 0 ≤ B ∧ (d : ℝ) < s ∧ ∀ x ∈ U, ∀ η ∈ H, ∀ ξ, Real.exp (L η x ξ) ≤ B * (1 + ‖ξ‖) ^ (-s) := by
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hb⟩, -, -⟩ := hK0
  obtain ⟨R, hR⟩ := hH.H_compact.isBounded.exists_norm_le
  have hCN := hH.CN_nonneg
  have hγ' := hH.γ'_nonneg_51h
  set D := R + ‖η0‖
  have hC : 0 ≤ C := by
    have h1 := (hb x₀ hx₀ 0).2
    have h2 : 0 < Real.exp (L η0 x₀ 0) := Real.exp_pos _
    have h3 : 0 < (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-2 * x₀.2.2) :=
      Real.rpow_pos_of_pos (by linarith [Partials19b.eNorm_nonneg (0 : Fin d → ℝ)]) _
    by_contra hneg
    have : C * (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-2 * x₀.2.2) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) h3
    linarith
  have hβm0 : 0 ≤ 2 * βm := by have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
                               linarith
  refine ⟨Real.exp (CN * D) * C, 2 * βm, by positivity, by linarith, fun x hx η hη ξ => ?_⟩
  have hdiff := hH.abs_L_sub_le_51h hx hη ξ
  have hw1 : GaussianLean.wEnv γ' ξ ≤ 1 := by
    unfold GaussianLean.wEnv
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) (by linarith)
  have hw0 := GaussianLean.wEnv_nonneg γ' ξ
  have hηD : ‖η - η0‖ ≤ D := (norm_sub_le _ _).trans (add_le_add (hR η hη) le_rfl)
  have hL : L η x ξ ≤ L η0 x ξ + CN * D := by
    have h1 : CN * ‖η - η0‖ * GaussianLean.wEnv γ' ξ ≤ CN * D := by
      calc CN * ‖η - η0‖ * GaussianLean.wEnv γ' ξ ≤ CN * ‖η - η0‖ * 1 :=
            mul_le_mul_of_nonneg_left hw1 (mul_nonneg hCN (norm_nonneg _))
        _ ≤ CN * D := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hηD hCN
    linarith [(abs_le.1 hdiff).2]
  have h2 := (hb x hx ξ).2
  have h3 : (1 + Partials19b.eNorm ξ) ^ (-2 * x.2.2) ≤ (1 + ‖ξ‖) ^ (-(2 * βm)) :=
    onePlus_rpow_le hβm0 (by linarith [hβ x hx]) ξ
  calc Real.exp (L η x ξ) ≤ Real.exp (L η0 x ξ + CN * D) := Real.exp_le_exp.2 hL
    _ = Real.exp (CN * D) * Real.exp (L η0 x ξ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (CN * D) * (C * (1 + ‖ξ‖) ^ (-(2 * βm))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) (Real.exp_pos _).le
    _ = _ := by ring

/-- **The covariance of the folded true density** `f_{A_h(ϑ₀^c+Δₙu),η}` (no clipping). -/
noncomputable def centNuisSigC (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) :
    Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
    (foldE (h n) (fun ξ => Real.exp (L η (centMap x₀ (h n) (Δ n) u) ξ))))

/-- **Continuity of the true covariance in `(u,η)`** on `centU Θ × H₁` (`Θ ⊆ U`, `H₁ ⊆ H`). -/
lemma AssHS.centNuisSigC_continuousOn (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hx₀ : x₀ ∈ U)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (N : ℕ → ℕ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Δ : ℕ → Fin (p + 2) → ℝ) {Θ : Set (Jet p)} (hΘU : Θ ⊆ U)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (n : ℕ) :
    ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => centNuisSigC L x₀ N h m Δ n b.1 b.2)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
  obtain ⟨B, s, hB, hs, hbd⟩ := hH.expL_unif_bound hx₀ (hKη η0 hH.η0_mem)
  set K := centU x₀ Θ h Δ n ×ˢ H1
  rw [continuousOn_iff_continuous_domRestrict]
  set G : K → (Fin d → ℝ) → ℝ := fun b ξ => Real.exp (L b.1.2 (centMap x₀ (h n) (Δ n) b.1.1) ξ)
  have hmemU : ∀ b : K, centMap x₀ (h n) (Δ n) b.1.1 ∈ U := fun b => hΘU b.2.1
  have hmemH : ∀ b : K, b.1.2 ∈ H := fun b => hH1 b.2.2
  have hGb : ∀ b : K, ∀ ξ, |G b ξ| ≤ B * (1 + ‖ξ‖) ^ (-s) := fun b ξ => by
    rw [abs_of_pos (Real.exp_pos _)]; exact hbd _ (hmemU b) _ (hmemH b) ξ
  have hGm : ∀ b : K, Measurable (G b) := fun b => by
    obtain ⟨-, -, hreg, -⟩ := hKη _ (hmemH b)
    exact (Real.continuous_exp.comp ((hreg _ (hmemU b)).1.continuous)).measurable
  have hGc : ∀ ξ, Continuous fun b : K => G b ξ := fun ξ => by
    have hc : ContinuousOn (fun z : Jet p × P3Vec r => L z.2 z.1 ξ) (U ×ˢ H') := (hH.C2 ξ).continuousOn
    have hg : Continuous fun b : K => (centMap x₀ (h n) (Δ n) b.1.1, b.1.2) :=
      ((continuous_centMap _ _ _).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)
    exact Real.continuous_exp.comp (hc.comp_continuous hg fun b => ⟨hmemU b, hH.H_sub (hmemH b)⟩)
  have hw := continuous_specCov_of_dominated (μ := (volume : Measure E)) (fun j => h n • zE (m n j))
    (w := fun b : K => (Ch (h n) : Set E).indicator (foldE (h n) (G b)))
    (fun b => ((P3FoldModelN.foldE_meas (hGm b) (h n)).indicator (measurableSet_Ch _)).aestronglyMeasurable)
    (fun ω => by
      by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]
        have := continuousOn_foldSum_param (S := Set.univ) (G := G) hs (hh n)
          (fun ξ => (hGc ξ).continuousOn) (fun t _ ξ => hGb t ξ) (WithLp.ofLp ω)
        exact continuousOn_univ.1 this
      · simp only [Set.indicator_of_notMem hω]
        exact continuous_const)
    (fun b₀ => ⟨(Ch (h n) : Set E).indicator (fun _ => B * foldOneConst 1 s d),
      (integrableOn_const (volume_Ch_ne_top _)).integrable_indicator (measurableSet_Ch _),
      Eventually.of_forall fun b ω => by
        by_cases hω : ω ∈ (Ch (h n) : Set E)
        · simp only [Set.indicator_of_mem hω]
          refine (abs_foldSum_le hs (hh n) (hGb b) (WithLp.ofLp ω)).trans ?_
          exact mul_le_mul_of_nonneg_left (foldSum_wpow_le hs (hh n) (hh1 n) _) hB
        · simp [Set.indicator_of_notMem hω]⟩)
  exact hw

end existsMax

section existsMax2

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- On `centU Θ × H` (`Θ ⊆ U`) the covariance of `centNuisCovU` is the true one, `centNuisSigC`. -/
lemma centNuisCovU_Sig_eq_C {Θ : Set (Jet p)} (hΘU : Θ ⊆ U) (n : ℕ) {u : P3Vec (p + 2)}
    (hu : u ∈ centU x₀ Θ h Δ n) {η : P3Vec r} (hη : η ∈ H) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η =
      centNuisSigC L x₀ N h m Δ n u η := by
  have e1 : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u =
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u := ite_eq_left (hΘU hu)
  have e2 : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u) =
      fun ξ => Real.exp (L η (centMap x₀ (h n) (Δ n) u) ξ) := by
    show (fun ξ => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n)
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).pt n u)) ξ)) = _
    rw [cnH_of_mem hη]
    rfl
  show specCov volume _ ((Ch (h n) : Set E).indicator (foldE (h n)
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
        ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n u)))) = _
  rw [e1, e2]
  rfl

/-- **Existence of a maximiser of the true likelihood** over `centU Θ × H₁` for compact `Θ ⊆ U` with `x₀ ∈ Θ` and
closed nonempty `H₁ ⊆ H`, at every stage and data point. -/
theorem exists_isMax_likU (A : P3Atoms (p + 2) r N) {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    have hpd : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, (centNuisSigC L x₀ N h m Δ n b.1 b.2).PosDef := fun b hb => by
      rw [← centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
      exact (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig_pd n b.1 b.2
    have hlog := continuousOn_log_mvGaussianPDFReal hC hpd (WithLp.toLp 2 (ω n))
    refine (hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n 0 η0)
      (WithLp.toLp 2 (ω n)))))).congr fun b hb => ?_
    unfold centNuisLikU P3CovData.logLikY
    rw [centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    rfl
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r => centNuisLikU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n b.1 b.2 ω)
        (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩

/-- `log(a/b) = log a - log b` form of `CovData.logLik` for positive definite covariances. -/
lemma log_mvG_div_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ} (hS : S.PosDef) (hT : T.PosDef)
    (z : EuclideanSpace ℝ ι) :
    Real.log (GaussianLean.Density.mvGaussianPDFReal S z / GaussianLean.Density.mvGaussianPDFReal T z) =
      Real.log (GaussianLean.Density.mvGaussianPDFReal S z) - Real.log (GaussianLean.Density.mvGaussianPDFReal T z) := by
  have pos : ∀ {R : Matrix ι ι ℝ}, R.PosDef → 0 < GaussianLean.Density.mvGaussianPDFReal R z := fun {R} hR => by
    unfold GaussianLean.Density.mvGaussianPDFReal
    have := hR.det_pos
    positivity
  exact Real.log_div (pos hS).ne' (pos hT).ne'

/-- **Existence of a maximiser of the true REML criterion** over `centU Θ × H₁` (as `exists_isMax_likU`). -/
theorem exists_isMax_lremlU (A : P3Atoms (p + 2) r N) {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r => centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    have hpd0 : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, (centNuisSigC L x₀ N h m Δ n b.1 b.2).PosDef := fun b hb => by
      rw [← centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
      exact (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig_pd n b.1 b.2
    have hCA : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => (Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n)
        (centU x₀ Θ h Δ n ×ˢ H1) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hC
    have hpd : ∀ b ∈ centU x₀ Θ h Δ n ×ˢ H1, ((Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n).PosDef :=
      fun b hb => posDef_AtSA (hpd0 b hb) (hAc n)
    have hlog := continuousOn_log_mvGaussianPDFReal hCA hpd (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n)))
    set C0 := (contrCov (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    refine (hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      (C0.Sig n 0 C0.η₀) (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n))))))).congr fun b hb => ?_
    have e1' : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData.Sig n
        (WithLp.ofLp b.1) b.2 = centNuisSigC L x₀ N h m Δ n b.1 b.2 := by
      show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 (WithLp.ofLp b.1)) b.2 = _
      rw [WithLp.toLp_ofLp, centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    have e1 : C0.Sig n (WithLp.ofLp b.1) b.2 = (Ac n)ᵀ * centNuisSigC L x₀ N h m Δ n b.1 b.2 * Ac n := by
      simp only [C0, contrCov]
      rw [e1']
      rfl
    show C0.logLik n (WithLp.ofLp b.1) b.2 (matCLM (Ac n)ᵀ (WithLp.toLp 2 (ω n))) = _
    unfold CovData.logLik
    rw [log_mvG_div_eq (C0.Sig_pd n _ _) (C0.Sig_pd n _ _), e1]
    rfl
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLremlU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Ac hAc n b.1 b.2 ω) (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩

/-- **Existence of a maximiser of the true profile criterion** over `centU Θ × H₁` (`Lpr = LA + Dpr`: the contrast
log-likelihood plus `½ log det XᵀΣ⁻¹X`, both continuous). -/
theorem exists_isMax_lprU (A : P3Atoms (p + 2) r N) {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘU : Θ ⊆ U)
    (hx₀Θ : x₀ ∈ Θ) {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    ∃ (u0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) (e0 : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r),
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).IsMax
        (centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk) (centU x₀ Θ h Δ) H1 u0 e0 := by
  have hcontOn : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ContinuousOn
      (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n b.1 b.2 ω)
      (centU x₀ Θ h Δ n ×ˢ H1) := by
    intro n ω
    set K := centU x₀ Θ h Δ n ×ˢ H1
    have hC := hH.centNuisSigC_continuousOn hx₀ hKη N hh hh1 m Δ hΘU hH1 n
    set D0 := meanDataOfSpan (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData X hX Ac
      hspan hk
    have hS' : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => D0.C.Sig n (WithLp.ofLp b.1) b.2) K := by
      refine hC.congr fun b hb => ?_
      show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n
        (WithLp.toLp 2 (WithLp.ofLp b.1)) b.2 = _
      rw [WithLp.toLp_ofLp, centNuisCovU_Sig_eq_C hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hΘU n hb.1 (hH1 hb.2)]
    -- contrast part
    have hCA : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => D0.contrastCov.Sig n (WithLp.ofLp b.1) b.2) K :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hS'
    have hlog := continuousOn_log_mvGaussianPDFReal hCA (fun b hb => D0.contrastCov.Sig_pd n _ _)
      (D0.contr n (WithLp.toLp 2 (ω n)))
    -- `Dpr` part
    have hinv : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r => (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹) K := by
      intro b hb
      have h1 : ContinuousAt Inv.inv (D0.C.Sig n (WithLp.ofLp b.1) b.2) := continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (D0.C.Sig_pd n _ _).det_pos.ne')
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun b : P3Vec (p + 2) × P3Vec r => D0.C.Sig n (WithLp.ofLp b.1) b.2) h1 (hS' b hb)
    have hXSX : ContinuousOn (fun b : P3Vec (p + 2) × P3Vec r =>
        ((D0.Mx n)ᵀ * (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹ * D0.Mx n).det) K :=
      (continuous_id.matrix_det).comp_continuousOn
        (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hinv)
    have hXSXpos : ∀ b ∈ K, 0 < ((D0.Mx n)ᵀ * (D0.C.Sig n (WithLp.ofLp b.1) b.2)⁻¹ * D0.Mx n).det := fun b hb =>
      (posDef_AtSA (D0.C.Sig_pd n _ _).inv (D0.M_inj n)).det_pos
    have hD := (hXSX.log fun b hb => (hXSXpos b hb).ne').const_mul (1 / 2 : ℝ)
    refine ((hlog.sub (continuousOn_const (c := Real.log (GaussianLean.Density.mvGaussianPDFReal
      (D0.contrastCov.Sig n 0 D0.contrastCov.η₀) (D0.contr n (WithLp.toLp 2 (ω n))))))).add
      (hD.sub (continuousOn_const (c := (1 / 2 : ℝ) * Real.log ((D0.Mx n)ᵀ * (D0.C.Sig n 0 D0.C.η₀)⁻¹ *
        D0.Mx n).det)))).congr fun b hb => ?_
    show D0.Lpr n (WithLp.ofLp b.1) b.2 (WithLp.toLp 2 (ω n)) = _
    rw [MLEJets.MeanE.MeanData.Lpr_eq]
    unfold MLEJets.MeanE.MeanData.LA MLEJets.MeanE.MeanData.Dpr CovData.logLik
    rw [log_mvG_div_eq (D0.contrastCov.Sig_pd n _ _) (D0.contrastCov.Sig_pd n _ _)]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hK : ∀ n, IsCompact (centU x₀ Θ h Δ n ×ˢ H1) := fun n =>
    (isCompact_centU hΘc h hΔ n).prod (hH.H_compact.of_isClosed_subset hcl hH1)
  have hKne : ∀ n, (centU x₀ Θ h Δ n ×ˢ H1).Nonempty := fun n =>
    ⟨(0, hne.some), ⟨by rw [centU_eq, Set.mem_preimage, centMap_zero]; exact hx₀Θ, hne.some_mem⟩⟩
  have key : ∀ n (ω : ∀ k, Fin (N k) → ℝ), ∃ b ∈ centU x₀ Θ h Δ n ×ˢ H1,
      IsMaxOn (fun b : P3Vec (p + 2) × P3Vec r =>
        centNuisLprU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm X hX Ac hspan hk n b.1 b.2 ω)
        (centU x₀ Θ h Δ n ×ˢ H1) b :=
    fun n ω => (hK n).exists_isMaxOn (hKne n) (hcontOn n ω)
  choose B hBK hBmax using key
  refine ⟨fun n ω => (B n ω).1, fun n ω => (B n ω).2, fun n ω => ⟨(hBK n ω).1, (hBK n ω).2, fun u hu η hη => ?_⟩⟩
  exact isMaxOn_iff.1 (hBmax n ω) (u, η) ⟨hu, hη⟩

end existsMax2

section consOnly

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (ML, `η₀ ∈ H₁`) for the true likelihood on any parameter box, given consistency only**: `centNuis_jointbeta_unclipped_51h` with the existence input discharged (`exists_isMax_likU`).
The only input not in the paper is **consistency** `P₀(ϑ̂ ∉ Θ) → 0` (a proof step: `thm:far-U`(a) and `cor:lk-near`
on the whole box), besides `hKunifEta` and the hypotheses on the auxiliary small box `Θ`. -/
theorem centNuis_jointbeta_unclipped_cons_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh,
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_unclipped_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hη0H1 uh eh hmax hcons => ?_⟩
  obtain ⟨u0, e0, hex⟩ := exists_isMax_likU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨η0, hη0H1⟩
  exact hT Cr hCr A0 nobs H1 hH1 hcl hη0H1 uh eh hmax ⟨u0, e0, hex⟩ hcons

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML, `η₀ ∈ H₁`) for the true criterion on any parameter box, given consistency only**:
`centNuis_jointbeta_reml_unclipped_51h` with the existence input discharged (`exists_isMax_lremlU`). -/
theorem centNuis_jointbeta_reml_unclipped_cons_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_unclipped_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax hcons => ?_⟩
  obtain ⟨u0, e0, hex⟩ := exists_isMax_lremlU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨η0, hη0H1⟩
  exact hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax ⟨u0, e0, hex⟩ hcons

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (profile ML, `η₀ ∈ H₁`) for the true criterion on any parameter box, given consistency only**:
`centNuis_jointbeta_prof_unclipped_51h` with the existence input discharged (`exists_isMax_lprU`). -/
theorem centNuis_jointbeta_prof_unclipped_cons_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀)
    {Θb : Set (Jet p)} (hΘb : Θ ⊆ Θb) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → η0 ∈ H1 →
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      Tendsto (fun n => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 {ω | uh n ω ∉ centU x₀ Θ h (centDelta Dd (L η0) x₀ h) n}) atTop (𝓝 0) →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0 ∧ ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_unclipped_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn hΘb
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax hcons => ?_⟩
  obtain ⟨u0, e0, hex⟩ := exists_isMax_lprU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) X hX Ac hspan hk
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨η0, hη0H1⟩
  exact hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hη0H1 uh eh hmax ⟨u0, e0, hex⟩ hcons

end consOnly

end MLEJets.Bridge
