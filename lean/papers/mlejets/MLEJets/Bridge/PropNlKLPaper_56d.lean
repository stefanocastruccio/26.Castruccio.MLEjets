import MLEJets.Bridge.NlKLCore_56d
import MLEJets.Bridge.PropNl_53x
import MLEJets.Bridge.P1CorVerifyDPaper

/-!
# `prop:nlkl` (Kullback–Leibler divergence with measurement error), paper level

Paper: `supp/part2.tex`, `ass:nlglobal`, `prop:nlkl`; `supp/notation.tex`, `ass:ident`, `ass:identeps`.

The family is the paper's (`P1ScoreLocal'`: `ass:ellip` at the truth and `ass:score`(a) on `U × H'` only).

* `AssNlGlobal_56d`: `ass:nlglobal`;
* `noisyLaw_56d P y ϑ σ²`: the law `N(0, Σ[f_{ϑ,η₀}] + σ²I)` of the noisy data at the locations `y`;
* `locSq_56d`: `|Δₙ⁻¹(ϑ^ε − ϑ₀^ε)|²`, `Δₙ = diag(Iₙ)^{-1/2}`, `Iₙ` the information about `(ϑ, σ_ε²)`, `σ_ε²` linear;
* `AssIdentEps_56d`: `ass:identeps`;
* **`nlkl_local_56d`** (`prop:nlkl`): both divergences, and `ass:identeps`, on the designs of `prop:nlorders` or `ass:nlregular`;
* **`prop_nlkl_paper_56d`**: the statement for `prop:nlorders` designs, as in the paper.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower ProbabilityTheory

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "wR" => GaussianLean.R1.wP

/-- **The parameter set of `ass:ident`, `ass:identeps`**: `Θ` a compact box with `ϑ₀` in its interior, `H` compact convex
with nonempty interior or a single point, `η₀ ∈ H`, `σ_ε²` in a compact `S ⊂ (0,∞)` with `σ₀²` in its interior, all
inside the set `U × H'` on which `ass:score`(a) holds. -/
structure ParamSet_56d (σ0sq : ℝ) (Θ : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (S : Set ℝ) : Prop where
  box : ∃ lo hi : Fin q → ℝ, Θ = Icc lo hi
  θ0_int : Θ ∈ 𝓝 P.θ0
  ΘU : Θ ⊆ P.U
  H_compact : IsCompact H
  H_convex : Convex ℝ H
  H_int : (interior H).Nonempty ∨ H = {P.η0}
  η0_mem : P.η0 ∈ H
  HH' : H ⊆ P.H'
  S_compact : IsCompact S
  S_pos : S ⊆ Ioi 0
  σ0_int : S ∈ 𝓝 σ0sq

/-- **`ass:nlglobal`** (supp/part2.tex). `par`: the parameter set. The score bounds of `ass:score`(a) on the convex
neighbourhood `U × H'` of `Θ × H` are fields of the family; the uniform power bounds of `ass:ellip` near `Θ × H` follow from
them (`ellip_unif_56d`). `diff`, `sdiff`, `sgrad`: at every parameter `log f` and its scores are differentiable in `ω ≠ 0`, the
gradients of the scores smaller by the factor `w₁`. `glob`: with `r_ϑ = f_{ϑ,η₀}/f_{ϑ₀,η₀} − 1` and
`Q_K(ϑ) = ∑_a(ϑ_a−ϑ₀_a)²∫_{|ω|≤K}m_a²`, `∫_{|ω|≤K}r_ϑ² ≥ cQ_K(ϑ) − C` for all `ϑ ∈ Θ` and all large `K`. -/
structure AssNlGlobal_56d (σ0sq : ℝ) (Θ : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (S : Set ℝ) : Prop where
  par : P.ParamSet_56d σ0sq Θ H S
  diff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (P.ℓ θ P.η0) ω
  sdiff : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) ω
  sgrad : ∃ C : ℝ, ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
    ‖fderiv ℝ (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) ω‖ ≤ C * ((1 + ‖ω‖) ^ (-P.γ a) * (1 + ‖ω‖)⁻¹)
  glob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
    c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', ((1 + ‖ω‖) ^ (-P.γ a)) ^ 2) - C ≤
      ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2

/-- **The law of the noisy data** `Z(t_k) + ε_k` at the locations `y`: `N(0, Σ[f_{ϑ,η₀}] + σ²I)`. -/
def noisyLaw_56d {k : ℕ} (y : Fin k → E) (θ : Fin q → ℝ) (σ2 : ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian 0 (specCov volume y (fun ω => Real.exp (P.ℓ θ P.η0 ω)) + σ2 • 1)

/-- `|Δₙ⁻¹((ϑ,σ²) − (ϑ₀,σ₀²))|²` with `Δₙ = diag(Iₙ)^{-1/2}`, `Iₙ = rawInfo_53x` the information about `(ϑ, σ_ε²)`. -/
def locSq_56d (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (n : ℕ) (θ : Fin q → ℝ) (σ2 : ℝ) : ℝ :=
  (∑ a : Fin q, ((θ a - P.θ0 a) / (1 / Real.sqrt (P.rawInfo_53x K x σ0sq n a.castSucc a.castSucc))) ^ 2) +
    ((σ2 - σ0sq) / (1 / Real.sqrt (P.rawInfo_53x K x σ0sq n (Fin.last q) (Fin.last q)))) ^ 2

/-- **`ass:identeps`**: `ass:ident` for the law of the noisy data with `ϑ^ε = (ϑ, σ_ε²)`. The parameter set; the power bounds of
`ass:ellip` with common constants and the domain of `ass:score`(a) on a neighbourhood of `Θ × H`; and
`KL(P_{ϑ,η₀,σ²} ‖ P_{ϑ₀,η₀,σ₀²}) ≥ c|Δₙ⁻¹(ϑ^ε−ϑ₀^ε)|² − C` on the parameter set for all large `n`. -/
structure AssIdentEps_56d (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (Θ : Set (Fin q → ℝ)) (H : Set (P2Vec r))
    (S : Set ℝ) : Prop where
  par : P.ParamSet_56d σ0sq Θ H S
  unif : ∃ ε > 0, thickening ε Θ ⊆ P.U ∧ thickening ε H ⊆ P.H' ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ θ ∈ thickening ε Θ, ∀ η ∈ thickening ε H, ∀ ω : E,
      c * (1 + ‖ω‖) ^ (-P.s) ≤ Real.exp (P.ℓ θ η ω) ∧ Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-P.s)
  kl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S, c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
    (InformationTheory.klDiv (P.noisyLaw_56d (x n) θ σ2) (P.noisyLaw_56d (x n) P.θ0 σ0sq)).toReal

/-- `ass:ellip` with common constants on a neighbourhood of `Θ × H`, from the score bounds. -/
theorem ellip_unif_56d {σ0sq : ℝ} {Θ : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {S : Set ℝ} (h : P.ParamSet_56d σ0sq Θ H S) :
    ∃ ε > 0, thickening ε Θ ⊆ P.U ∧ thickening ε H ⊆ P.H' ∧ ∃ c C : ℝ, 0 < c ∧
      ∀ θ ∈ thickening ε Θ, ∀ η ∈ thickening ε H, ∀ ω : E,
        c * (1 + ‖ω‖) ^ (-P.s) ≤ Real.exp (P.ℓ θ η ω) ∧ Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-P.s) := by
  obtain ⟨lo, hi, hΘ⟩ := h.box
  have hΘc : IsCompact Θ := hΘ ▸ isCompact_Icc
  obtain ⟨ε1, hε1, h1⟩ := hΘc.exists_thickening_subset_open P.U_open h.ΘU
  obtain ⟨ε2, hε2, h2⟩ := h.H_compact.exists_thickening_subset_open P.H'_open h.HH'
  have hb1 := hΘc.isBounded.thickening (δ := min ε1 ε2)
  have hb2 := h.H_compact.isBounded.thickening (δ := min ε1 ε2)
  obtain ⟨R1, hR1⟩ := hb1.subset_closedBall P.θ0
  obtain ⟨R2, hR2⟩ := hb2.subset_closedBall P.η0
  set B : ℝ := q * P.Cℓ * |R1| + P.Cℓ * |R2|
  refine ⟨min ε1 ε2, lt_min hε1 hε2, (thickening_mono (min_le_left _ _) _).trans h1,
    (thickening_mono (min_le_right _ _) _).trans h2, P.c0 * Real.exp (-B), P.C0 * Real.exp B,
    mul_pos P.c0_pos (Real.exp_pos _), fun θ hθ η hη ω => ?_⟩
  have h3 := P.ℓ_sub_le (h1 (thickening_mono (min_le_left _ _) _ hθ)) (h2 (thickening_mono (min_le_right _ _) _ hη)) ω
  have h4 : ‖θ - P.θ0‖ ≤ |R1| := by
    have := mem_closedBall.1 (hR1 hθ); rw [dist_eq_norm] at this; exact this.trans (le_abs_self _)
  have h5 : ‖η - P.η0‖ ≤ |R2| := by
    have := mem_closedBall.1 (hR2 hη); rw [dist_eq_norm] at this; exact this.trans (le_abs_self _)
  have hC := P.Cℓ_nonneg
  have h6 : |P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω| ≤ B := by
    refine h3.trans ?_
    simp only [B]; gcongr
  have e1 : Real.exp (P.ℓ θ η ω) = Real.exp (P.ℓ P.θ0 P.η0 ω) * Real.exp (P.ℓ θ η ω - P.ℓ P.θ0 P.η0 ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 := abs_le.1 h6
  have hC0 : 0 ≤ P.C0 * (1 + ‖ω‖) ^ (-P.s) := (Real.exp_pos _).le.trans (P.hi ω)
  rw [e1]
  constructor
  · calc P.c0 * Real.exp (-B) * (1 + ‖ω‖) ^ (-P.s) = P.c0 * (1 + ‖ω‖) ^ (-P.s) * Real.exp (-B) := by ring
      _ ≤ _ := mul_le_mul (P.lo ω) (Real.exp_le_exp.2 h7.1) (Real.exp_pos _).le (Real.exp_pos _).le
  · calc _ ≤ P.C0 * (1 + ‖ω‖) ^ (-P.s) * Real.exp B :=
          mul_le_mul (P.hi ω) (Real.exp_le_exp.2 h7.2) (Real.exp_pos _).le hC0
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **`prop:nlkl` on both design classes.** Under `ass:nlnondeg` (`hγd`: `γ_a ≤ d/2`; `hnd`) and `ass:nlglobal`, for locations in
a bounded `D`, repeats allowed, `Kₙ → ∞`, satisfying the design hypothesis of `prop:nlorders` or `ass:nlregular`: there are
`c > 0`, `C` such that for all large `n`, on the whole parameter set, both Kullback–Leibler divergences between the laws of the
noisy data at `(ϑ, η₀, σ²)` and at `(ϑ₀, η₀, σ₀²)` are at least `c|Δₙ⁻¹(ϑ^ε−ϑ₀^ε)|² − C`; and `ass:identeps` holds. -/
theorem nlkl_local_56d {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {Θ : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {S : Set ℝ} (hg : P.AssNlGlobal_56d σ0sq Θ H S)
    {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hK : Tendsto K atTop atTop)
    (hdes : P1ScoreFamily.NlDesign_56d P.s D K x) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S,
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) θ σ2) (P.noisyLaw_56d (x n) P.θ0 σ0sq)).toReal ∧
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) P.θ0 σ0sq) (P.noisyLaw_56d (x n) θ σ2)).toReal) ∧
    P.AssIdentEps_56d K x σ0sq Θ H S := by
  classical
  suffices hmain : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S,
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) θ σ2) (P.noisyLaw_56d (x n) P.θ0 σ0sq)).toReal ∧
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) P.θ0 σ0sq) (P.noisyLaw_56d (x n) θ σ2)).toReal by
    refine ⟨hmain, hg.par, P.ellip_unif_56d hg.par, ?_⟩
    obtain ⟨c, C, hc, h⟩ := hmain
    exact ⟨c, C, hc, h.mono fun n hn θ hθ σ2 hσ2 => (hn θ hθ σ2 hσ2).1⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨lo, hi, hΘ⟩ := hg.par.box
  have hΘc : IsCompact Θ := hΘ ▸ isCompact_Icc
  have hΘcv : Convex ℝ Θ := hΘ ▸ convex_Icc _ _
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hg.par.θ0_int
  -- a global extension that agrees with the family on `Θ`
  obtain ⟨Dr, εm, hεm, hmarg⟩ := (P1ScoreLocal'.toLocal P).exists_retData hΘc hΘcv hg.par.ΘU hθ0
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
  set Q := P1ScoreLocal.RetData.extend Dr 1 one_pos with hQ
  have hℓ : ∀ θ ∈ Θ, Q.ℓ θ Q.η0 = P.ℓ θ P.η0 := fun θ hθ => funext (P.ret_ℓ_eq Dr one_pos (hΘW hθ))
  have hℓ0 : Q.ℓ Q.θ0 Q.η0 = P.ℓ P.θ0 P.η0 := hℓ P.θ0 hθ0
  have hw : ∀ a (ω : E), wR (P.γ a) ω = (1 + ‖ω‖) ^ (-P.γ a) := fun a ω => rfl
  have hw1 : ∀ ω : E, wR 1 ω = (1 + ‖ω‖)⁻¹ := fun ω => Real.rpow_neg_one _
  -- the integrated gradient bound
  obtain ⟨AL, hAL⟩ := hg.sgrad
  have hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (fderiv ℝ (P.ℓ θ P.η0) ω) ω :=
    fun θ hθ ω hω => (hg.diff θ hθ ω hω).hasFDerivAt
  have hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖fderiv ℝ (P.ℓ θ P.η0) ω - fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤
        max AL 0 * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) ω * wR 1 ω) := fun θ hθ ω hω =>
    P.ldiff_of_scoreGrad_E hΘcv hg.par.ΘU hθ0 (fun θ ω => fderiv ℝ (P.ℓ θ P.η0) ω) hLd (le_max_right _ _)
      (fun θ' hθ' a ω' hω' => ⟨_, (hg.sdiff θ' hθ' a ω' hω').hasFDerivAt, (hAL θ' hθ' a ω' hω').trans (by
        rw [hw, hw1]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) hθ hω
  have hrTh : ∀ θ ∈ Θ, Q.rTh θ = fun ω => Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 :=
    fun θ hθ => by funext ω; unfold P1ScoreFamily.rTh; rw [hℓ θ hθ, hℓ0]
  have hΘQ : Θ ⊆ Q.U := hΘW
  have hSc := hg.par.S_compact
  obtain ⟨c, C, hc, hKL⟩ := Q.nlkl_core_56d K x σ0sq hσ hd hγd
    (by rw [hℓ0]; exact hnd.1) hΘQ hθ0 (fun θ ω => fderiv ℝ (P.ℓ θ P.η0) ω) (A := max AL 0)
    (fun θ hθ ω hω => by rw [hℓ θ hθ]; exact hLd θ hθ ω hω) hLdiff (by
      obtain ⟨cg, hcg, Cg, h⟩ := hg.glob
      refine ⟨cg, hcg, Cg, h.mono fun K' hK' θ hθ => ?_⟩
      rw [hrTh θ hθ]; exact hK' θ hθ) hSc hg.par.S_pos hK hD hdes
  refine ⟨c, C, hc, hKL.mono fun n hn θ hθ σ2 hσ2 => ?_⟩
  have h1 := hn θ hθ σ2 hσ2
  have hI0 : ∀ a, 0 ≤ P.rawInfo_53x K x σ0sq n a a := fun a => by
    have h2 := Q.rawInfo_quad_nonneg K x σ0sq hσ n (Pi.single a 1)
    rw [P.rawInfo_ext_53x K x σ0sq Dr one_pos] at h2
    simpa [Matrix.mulVec_single] using h2
  have hloc : P.locSq_56d K x σ0sq n θ σ2 =
      (∑ a : Fin q, Q.rawInfo K x σ0sq n a.castSucc a.castSucc * (θ a - Q.θ0 a) ^ 2) +
        Q.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) * (σ2 - σ0sq) ^ 2 := by
    rw [P.rawInfo_ext_53x K x σ0sq Dr one_pos]
    have e : ∀ (a : Fin (q + 1)) (v : ℝ), (v / (1 / Real.sqrt (P.rawInfo_53x K x σ0sq n a a))) ^ 2 =
        P.rawInfo_53x K x σ0sq n a a * v ^ 2 := fun a v => by
      rw [div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (hI0 a)]; ring
    unfold locSq_56d
    rw [e]
    congr 1
    exact Finset.sum_congr rfl fun a _ => e _ _
  have hlaw : ∀ θ ∈ Θ, ∀ s, multivariateGaussian 0 (Q.nlSigK_56d (x n) θ s) = P.noisyLaw_56d (x n) θ s :=
    fun θ hθ s => by unfold P1ScoreFamily.nlSigK_56d noisyLaw_56d; rw [hℓ θ hθ]
  have hlaw0 : multivariateGaussian 0 (Q.nlSigK_56d (x n) Q.θ0 σ0sq) = P.noisyLaw_56d (x n) P.θ0 σ0sq :=
    hlaw P.θ0 hθ0 σ0sq
  rw [← hloc, hlaw θ hθ, hlaw0] at h1
  exact h1

/-- **`prop:nlkl`** (supp/part2.tex): under the hypotheses of `prop:nlorders` (`ass:nlnondeg`; fill distance `≤ C₀n^{-1/d}` on a
set with nonempty interior, locations in a bounded set, repeats allowed) and `ass:nlglobal`, there are `c > 0`, `C` such that for
large `n` the Kullback–Leibler divergence of the law of the noisy data at `(ϑ, η₀, σ²)` from that at `(ϑ₀, η₀, σ₀²)`, and also the
reverse divergence, is at least `c|Δₙ⁻¹(ϑ^ε−ϑ₀^ε)|² − C` on the parameter set. Hence `ass:identeps` holds. -/
theorem prop_nlkl_paper_56d {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x)
    {Θ : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {S : Set ℝ} (hg : P.AssNlGlobal_56d σ0sq Θ H S)
    {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hK : Tendsto K atTop atTop)
    (hdes : P1ScoreFamily.QuasiUnifK2 D K x) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, ∀ σ2 ∈ S,
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) θ σ2) (P.noisyLaw_56d (x n) P.θ0 σ0sq)).toReal ∧
      c * P.locSq_56d K x σ0sq n θ σ2 - C ≤
        (InformationTheory.klDiv (P.noisyLaw_56d (x n) P.θ0 σ0sq) (P.noisyLaw_56d (x n) θ σ2)).toReal) ∧
    P.AssIdentEps_56d K x σ0sq Θ H S :=
  P.nlkl_local_56d hσ hd hγd hnd hg hD K x hK (Or.inl hdes)

end MLEJets.Bridge.P1ScoreLocal'
end
