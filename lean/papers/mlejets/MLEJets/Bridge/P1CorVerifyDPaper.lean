import MLEJets.Bridge.P1QuidentBFinal
import MLEJets.Bridge.P1CorVerifyIdentFull
import MLEJets.Bridge.P1CorVerifyCPaperB2
import MLEJets.Bridge.P1CorVerifyAPaper

/-!
# `cor:verify`(d), known smoothness, at paper level: no named input, full `ass:ident`, and `thm:main1`(b)

Paper: `supp/part1.tex` l.257-260 (`cor:verify`(d)), `ass:quasi` l.602-605, Construction 3 l.607-611,
`prop:quorders` l.613-636, `prop:quident` l.639-651; `supp/part2.tex` `ass:nlnondeg` l.94-98, `ass:nlglobal`
l.167-175; `supp/notation.tex` `ass:ellip` l.26-28, `ass:score`(a) l.33-37, `ass:info` l.51-53, `ass:ident` l.58-61;
`supp/tool_trace.tex` `ass:tr-density` l.72-77.

Library (no paper content):
* `ldiff_of_scoreGrad_E`: on `E = ℝ^d` with its Euclidean norm, `|∇_ω log f_ϑ - ∇_ω log f_{ϑ₀}| ≤
  K∑_a|ϑ_a-ϑ₀_a|w_{γ_a}w_1` from the score-gradient bound `|∇_ω ∂_a log f_ϑ| ≤ Kw_{γ_a}w_1` on a convex `Θ`
  (the `E`-version of `P1ScoreLocal'.Ldiff_of_score_grad`).
* `slowVar_of_gradLog`: `|∇_ω log f₀| ≤ C(1+|ω|)⁻¹` off the origin gives `ass:tr-density`(ii) (`SlowVar f₀`).

Paper-specific:
* **`P1ScoreLocal'.cor_verify_d_paper`**: `cor:verify`(d) with the smoothness known, on the concrete Part 1 model
  of `genmle_paper_F5` (the `retΘ` extension of `P : P1ScoreLocal'`, equal to the family near `Θ × H`), from the
  paper's assumptions only. `QuPbInputs` (Construction 3) and step (b) of `prop:quident` are derived
  (`quPbInputs_concrete`, `quident_b_concrete`); conclusions: `ass:info`, `ass:ident` (full `IdentAss`), and both
  clauses of `thm:main1`(b) (`genmle_paper_F5`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Skeleton.LK MLEJets.Part1Lower GaussianLean.Taper

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wR" => GaussianLean.R1.wP

lemma continuous_wP (γ : ℝ) : Continuous (GaussianLean.R1.wP (d := d) γ) := by
  unfold GaussianLean.R1.wP
  exact (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0:ℝ) < 1 + ‖ω‖).ne'

lemma wP_nonneg' (γ : ℝ) (ω : E) : 0 ≤ wR γ ω := by unfold GaussianLean.R1.wP; positivity

lemma wP_one_eq (ω : E) : wR 1 ω = 1 / (1 + ‖ω‖) := by
  unfold GaussianLean.R1.wP; rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]

/-- **`ass:tr-density`(ii) from the gradient bound** `|∇_ω log f₀| ≤ C(1+|ω|)⁻¹` off the origin. -/
theorem slowVar_of_gradLog {ℓ0 : E → ℝ} (L : E → (E →L[ℝ] ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ ω : E, ω ≠ 0 → HasFDerivAt ℓ0 (L ω) ω) (hb : ∀ ω : E, ω ≠ 0 → ‖L ω‖ ≤ C * wR 1 ω) :
    SlowVar fun ω : E => Real.exp (ℓ0 ω) := by
  have hne : ∀ x : E, 1 ≤ ‖x‖ → x ≠ 0 := fun x hx h => by rw [h, norm_zero] at hx; linarith
  have h := hslow_of_gradLog (ℓ0 := ℓ0) (ρ1 := 1) hC (fun x hx => (hd x (hne x hx)).differentiableAt)
    (fun x hx => by
      rw [(hd x (hne x hx)).fderiv]
      have := hb x (hne x hx); rw [wP_one_eq] at this; rwa [mul_one_div] at this)
  intro R η hη
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun ω ζ _ hζ => ?_⟩
    have : ζ = 0 := norm_le_zero_iff.1 (hζ.trans hR)
    rw [this, add_zero]
    nlinarith [Real.exp_pos (ℓ0 ω)]
  obtain ⟨ρ, hρ⟩ := h R hR η hη
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  have := hρ ω ζ hω hζ
  rwa [div_le_iff₀ (Real.exp_pos _)] at this

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

/-- **The integrated `ω`-gradient bound on `ℝ^d` (Euclidean norm) from the score-gradient bound** of
`ass:score`(a) at every point (`ass:nlglobal`): if `∇_ω log f_ϑ = L_ϑ` and `|∇_ω ∂_a log f_ϑ| ≤ Kw_{γ_a}w_1` off `0`
for `ϑ` in a convex `Θ ∋ ϑ₀`, `Θ ⊆ U`, then `|L_ϑ - L_{ϑ₀}| ≤ K∑_a|ϑ_a-ϑ₀_a|w_{γ_a}w_1` (mean value theorem in `ϑ`
along the segment and in `ω` on small balls). -/
lemma ldiff_of_scoreGrad_E {Θ : Set (Fin q → ℝ)} (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ))
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 → ∃ S : E →L[ℝ] ℝ,
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) S ω ∧ ‖S‖ ≤ K * (wR (P.γ a) ω * wR 1 ω))
    {θ : Fin q → ℝ} (hθ : θ ∈ Θ) {w : E} (hw : w ≠ 0) :
    ‖Lω θ w - Lω P.θ0 w‖ ≤ K * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) w * wR 1 w) := by
  set W : Fin q → E → ℝ := fun a z => wR (P.γ a) z * wR 1 z with hWdef
  have hWc : ∀ a, Continuous (W a) := fun a => (continuous_wP _).mul (continuous_wP _)
  have hφ : HasFDerivAt (fun w' : E => P.ℓ θ P.η0 w' - P.ℓ P.θ0 P.η0 w') (Lω θ w - Lω P.θ0 w) w :=
    (hLd θ hθ w hw).sub (hLd P.θ0 hθ0 w hw)
  set A := ∑ a, |θ a - P.θ0 a| with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set T := K * A + 1 with hTdef
  have hT : 0 < T := by positivity
  set ε' := ε / T with hε'def
  have hε' : 0 < ε' := div_pos hε hT
  have hnb : ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ ∀ a, W a z < W a w + ε' := by
    refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 w, z ≠ 0 from isOpen_ne.mem_nhds hw) ?_
    rw [eventually_all]; intro a
    exact (hWc a).continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnb
  set Cl := K * ∑ a, |θ a - P.θ0 a| * (W a w + ε') with hCldef
  have hWn : ∀ a z, 0 ≤ W a z := fun a z => mul_nonneg (wP_nonneg' _ _) (wP_nonneg' _ _)
  have hCl0 : 0 ≤ Cl := mul_nonneg hK (Finset.sum_nonneg fun a _ =>
    mul_nonneg (abs_nonneg _) (by linarith [hWn a w]))
  have hlip : ∀ᶠ y in 𝓝 w, ‖(P.ℓ θ P.η0 y - P.ℓ P.θ0 P.η0 y) -
      (P.ℓ θ P.η0 w - P.ℓ P.θ0 P.η0 w)‖ ≤ Cl * ‖y - w‖ := by
    filter_upwards [Metric.ball_mem_nhds w hδ] with y hy
    have hsa : ∀ θ' ∈ Θ, ∀ a, |P.Dℓ θ' P.η0 y (Pi.single a 1) -
        P.Dℓ θ' P.η0 w (Pi.single a 1)| ≤ K * (W a w + ε') * ‖y - w‖ := by
      intro θ' hθ' a
      have := (convex_ball w δ).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w' : E => P.Dℓ θ' P.η0 w' (Pi.single a 1)) (C := K * (W a w + ε'))
        (fun z hz => (hS θ' hθ' a z (hball z hz).1).choose_spec.1.differentiableAt)
        (fun z hz => by
          obtain ⟨S, hS1, hS2⟩ := hS θ' hθ' a z (hball z hz).1
          rw [hS1.fderiv]; exact hS2.trans (mul_le_mul_of_nonneg_left ((hball z hz).2 a).le hK))
        (Metric.mem_ball_self hδ) hy
      simpa only [Real.norm_eq_abs] using this
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, P.θ0 + t • (θ - P.θ0) ∈ Θ := fun t ht => hΘcv.add_smul_sub_mem hθ0 hθ ht
    set G : ℝ → ℝ := fun t => P.ℓ (P.θ0 + t • (θ - P.θ0)) P.η0 y -
      P.ℓ (P.θ0 + t • (θ - P.θ0)) P.η0 w with hGdef
    set G' : ℝ → ℝ := fun t => P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 y (θ - P.θ0) -
      P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 w (θ - P.θ0) with hG'def
    have hGd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' t) (Icc 0 1) t := by
      intro t ht
      have hpath : HasDerivAt (fun t : ℝ => P.θ0 + t • (θ - P.θ0)) (θ - P.θ0) t := by
        simpa using ((hasDerivAt_id t).smul_const (θ - P.θ0)).const_add P.θ0
      have hU := hΘU (hmem t ht)
      have h1 := (P.d1 _ hU P.η0 P.η0_mem y).comp_hasDerivAt t hpath
      have h2 := (P.d1 _ hU P.η0 P.η0_mem w).comp_hasDerivAt t hpath
      exact (h1.sub h2).hasDerivWithinAt
    have hGb : ∀ t ∈ Ico (0 : ℝ) 1, ‖G' t‖ ≤ Cl * ‖y - w‖ := by
      intro t ht
      have hθt := hmem t (Ico_subset_Icc_self ht)
      simp only [hG'def]
      rw [clm_apply_eq_sum_single, clm_apply_eq_sum_single, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hCldef, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul]
      calc |θ a - P.θ0 a| * |P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 y (Pi.single a 1) -
            P.Dℓ (P.θ0 + t • (θ - P.θ0)) P.η0 w (Pi.single a 1)|
          ≤ |θ a - P.θ0 a| * (K * (W a w + ε') * ‖y - w‖) :=
            mul_le_mul_of_nonneg_left (hsa _ hθt a) (abs_nonneg _)
        _ = K * (|θ a - P.θ0 a| * (W a w + ε')) * ‖y - w‖ := by ring
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hGd hGb 1 (right_mem_Icc.2 zero_le_one)
    have e1 : G 1 - G 0 = (P.ℓ θ P.η0 y - P.ℓ P.θ0 P.η0 y) - (P.ℓ θ P.η0 w - P.ℓ P.θ0 P.η0 w) := by
      simp only [hGdef, one_smul, zero_smul, add_zero, add_sub_cancel]; ring
    rw [← e1]
    simpa using hmv
  have hb := hφ.le_of_lip' hCl0 hlip
  refine hb.trans ?_
  have hKA : K * A * ε' ≤ ε := by
    rw [hε'def, ← mul_div_assoc, div_le_iff₀ hT]
    nlinarith
  have : Cl = K * ∑ a, |θ a - P.θ0 a| * W a w + K * A * ε' := by
    rw [hCldef, hAdef]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this]
  linarith

lemma ret_ℓ_eq (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {θ : Fin q → ℝ} (hθ : θ ∈ D.W) (ω : E) :
    (D.extend R hR).ℓ θ (D.extend R hR).η0 ω = P.ℓ θ P.η0 ω :=
  D.ℓe_eq R hR (θ := θ) (η := P.toLocal.η0) hθ ⟨P.η0_mem, mem_ball_self hR⟩ ω

section Main

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

set_option maxHeartbeats 1600000 in
/-- **`cor:verify`(d), quasi-uniform designs, smoothness known, from the paper's assumptions only**
(`supp/part1.tex` l.257-260: "under Assumptions `ass:ellip` and `ass:scorebounds`, for every jet satisfying the
nondegeneracy condition of Assumption `ass:nlnondeg` (Proposition `prop:quorders`) … Assumption `ass:info` holds, and
Assumption `ass:ident` holds under … Assumption `ass:nlglobal` (Proposition `prop:quident`)", and l.245 "Theorem
`thm:main1`(b) applies"). Model: `P : P1ScoreLocal'` (`ass:ellip` at the truth, `ass:score`(a) on `U × H'`), its
`retΘ` extension `Pe` (equal to `P` with all derivatives on a neighbourhood of `Θ × (H' ∩ B(η₀,R))`), the data on the
design `x n` of `Kₙ` distinct points. Hypotheses → paper:
* `hΘc, hΘcv, hΘU, hΘ`: `Θ` compact convex with `ϑ₀` in its interior, inside `U` (`ass:ident` l.59, a box is a case);
  `hC2`: `log f` is `C²` in the parameters on `U × H'` (`ass:score`(a) l.34);
* design: `hx`, `hK1`, `hKt`, `hDb`, `hxD` (`Kₙ ≥ 1` distinct points in the bounded `D`, `Kₙ → ∞`), and the first
  part of `ass:quasi` (l.603): `K₂` with nonempty interior on which the fill distance is `≤ C_f Kₙ^{-1/d}` (`K₂` need
  not be compact or inside `D`);
* `ass:nlnondeg` (`supp/part2.tex` l.95-97; its power bounds on `f₀` and `|s_a| ≤ Cw_{γ_a}` are fields of `P`):
  `hγd` (`γ_a ≤ d/2`), `hdiff, hgrad` (`|∇s_a| ≤ C(1+|ω|)^{-γ_a-1}`), `hbl` (`b_a(K)² ≥ c∫_{1≤|ω|≤K}w_{γ_a}²`), `hgr`
  (the Gram matrix of `(s_a/b_a(K))` has eigenvalues bounded below); `ass:tr-density`(ii) is derived
  (`slowVar_of_gradLog`, from `hLb` at `ϑ₀`);
* `ass:nlglobal` (l.167-175, noise absent, nuisance at `η₀`): `ass:score`(a) "with the bounds on gradients in `ω` at
  every point": `hLd, hLb` (`|∇_ω log f_ϑ| ≤ Cw_1`), `hSd, hSb` (`|∇_ω ∂_a log f_ϑ| ≤ Cw_{γ_a}w_1`), at every
  `ϑ ∈ Θ`, `ω ≠ 0`; and `hglob`, verbatim: `∫_{|ω|≤K}r_ϑ² ≥ cQ_K(ϑ) - C` for all `ϑ ∈ Θ` and all large `K`;
* `H`: `H ⊆ H'`, compact, convex, `η₀ ∈ H`, nonempty interior (`ass:ident` l.59; the uniformity on a neighbourhood
  of `Θ × H` is `H ⊆ H'`), `H ⊆ B(η₀,R)` (the radius of the extension), `η* ∈ H`.
Conclusions: `ass:info` (`InfoAss`), `ass:ident` (`IdentAss`), and both clauses of `thm:main1`(b)
(`genmle_paper_F5`): with the nuisance fixed at `η*` or maximised over `H`, every maximiser selection has
`Δₙ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands and attains the minimax bound under every `P_{ϑ₀,η}`, `η ∈ H`; with dense
design points, `η̂` converges to the maximisers of the field likelihood. -/
theorem cor_verify_d_paper (hd : 1 ≤ d) (hC2 : P.ScoreC2)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * wR 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 → ‖Sω θ a ω‖ ≤ AL * (wR (P.γ a) ω * wR 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let M := P1ScoreFamily.model (Pe) K x hx Θ D (P1ScoreFamily.fieldO (Pe) K x hx D)
      (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField (Pe).μ0] AsymptoticStats.fieldLogLik (Pe).μ0 D ((Pe).Qf η)) ∧
          MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q) (Pe).μ0 x Lc H S) := by
  intro M
  set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
  obtain ⟨εm, hεm, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU hθ0
  have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
  have hΘU' : Θ ⊆ (Pe).U := hΘW
  have hγd' : ∀ a, 2 * (Pe).γ a ≤ d := hγd
  have hsc : ∀ a, (Pe).sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (ret_sc_q P Dr hR a)
  have hℓ : ∀ θ ∈ Θ, (Pe).ℓ θ (Pe).η0 = P.ℓ θ P.η0 := fun θ hθ => funext (P.ret_ℓ_eq Dr hR (hΘW hθ))
  have hℓ0 : (Pe).ℓ (Pe).θ0 (Pe).η0 = P.ℓ P.θ0 P.η0 := hℓ P.θ0 hθ0
  -- `ass:tr-density`(ii) from the gradient bound at the truth
  have hslow : SlowVar fun ω : E => Real.exp ((Pe).ℓ (Pe).θ0 (Pe).η0 ω) := by
    rw [hℓ0]; exact slowVar_of_gradLog (Lω P.θ0) hAL (hLd P.θ0 hθ0) (hLb P.θ0 hθ0)
  -- the integrated `ω`-gradient bound of `quident_b_concrete`
  have hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ AL * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) ω * wR 1 ω) :=
    fun θ hθ ω hω => P.ldiff_of_scoreGrad_E hΘcv hΘU hθ0 Lω hLd hAL
      (fun θ' hθ' a ω' hω' => ⟨Sω θ' a ω', hSd θ' hθ' a ω' hω', hSb θ' hθ' a ω' hω'⟩) hθ hω
  have hLd' : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt ((Pe).ℓ θ (Pe).η0) (Lω θ ω) ω := fun θ hθ ω hω => by
    rw [hℓ θ hθ]; exact hLd θ hθ ω hω
  have hrTh : ∀ θ ∈ Θ, (Pe).rTh θ = fun ω => Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 :=
    fun θ hθ => by
      funext ω; show Real.exp ((Pe).ℓ θ (Pe).η0 ω) / Real.exp ((Pe).ℓ (Pe).θ0 (Pe).η0 ω) - 1 = _
      rw [hℓ θ hθ, hℓ0]
  have hglob' : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - (Pe).θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR ((Pe).γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Pe).rTh θ ω ^ 2 := by
    obtain ⟨c, hc, C, hev⟩ := hglob
    exact ⟨c, hc, C, hev.mono fun K' hK' θ hθ => by rw [hrTh θ hθ]; exact hK' θ hθ⟩
  have hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKt
  -- step (b) of `prop:quident` and Construction 3
  have hB := (Pe).quident_b_concrete hd hγd' hslow hΘU' hθ0 Lω hLd' hLdiff hglob' hx hK₂ hK hfill
  have hdiff' : ∀ b, Differentiable ℝ ((Pe).sc b) := fun b => by rw [hsc]; exact hdiff b
  have hgrad' : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ ((Pe).sc b) ω‖ ≤ Cg * wR ((Pe).γ b + 1) ω := by
    obtain ⟨Cg, h⟩ := hgrad; exact ⟨Cg, fun b ω => by rw [hsc]; exact h b ω⟩
  have hbl' : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * (Pe).γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (Pe).sc b ω ^ 2 := by
    obtain ⟨cb, hcb, h⟩ := hbl; exact ⟨cb, hcb, h.mono fun K' hK' b => by rw [hsc]; exact hK' b⟩
  have hgr' : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), (Pe).sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * (Pe).sc b ω) ^ 2 := by
    obtain ⟨lam, hlam, h⟩ := hgr
    exact ⟨lam, hlam, h.mono fun K' hK' v => by simp only [hsc]; exact hK' v⟩
  obtain ⟨Q, Sf, τ, ε₀, hpb⟩ := (Pe).quPbInputs_concrete hd hγd' hslow hdiff' hgrad' hbl' hgr' hx hK₂ hK hfill
  obtain ⟨hinfo, hHK⟩ := cor_verify_d_bessel (Pe) hx (O := (Pe).fieldO K x hx D) (Dset := D) hd hKt hγd' hΘU'
    hDb hxD hpb hB
  have hH' : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hid : IdentAss M H := (Pe).identAss_of_HK hHK hH' hHc hHv hη₀ hint
  have hml := genmle_paper_F5 P hR hx hΘc hΘcv hΘU hΘ hC2 hDb hxD hK1 hKt hγd hinfo hid hH hHR hηs
  exact ⟨hinfo, hid, hml.1, hml.2⟩

end Main

end P1ScoreLocal'

end MLEJets.Bridge
