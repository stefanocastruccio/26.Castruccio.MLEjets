import MLEJets.Bridge.QuCommuteNlTruth_56d
import MLEJets.Bridge.NlBetaAtEta_56d
import MLEJets.Bridge.NlRegularWitness_55f
import MLEJets.Bridge.QuasiGrid_56d
import MLEJets.Bridge.ThmPart2_55j

/-!
# `prop:qucommute`, both halves

Paper: `supp/part1.tex` l.706. `qucommute_noiseless_56d`: the noiseless half at every fixed nuisance value.
`famWP_qucommute_nl_56d`: non-vacuity of the noiseless half (Matérn, `d = 4`). `prop_qucommute_paper_56d`: the bundle.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.NlBetaFamily

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower

variable {d q r : ℕ} (P : NlBetaFamily q r d)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

variable (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (xd n))

/-- **`prop:qucommute` without measurement error, any nuisance fixed.** `ass:nlbeta` at `(ϑ₀, η₀)` (only (i)–(ii) are used) with
`ass:F`(iii) at the nuisance value; designs of `thm:designs`(ii) (`D` bounded, `|∂D| = 0`, `ass:design`) and of
`prop:quorders` (fill distance `≤ C_hn^{-1/d}` on a set with nonempty interior, points `≥ c_sn^{-1/d}` apart); one coordinate `J`
of the boundary order, `|ω|^ds_J² → A`, the others of lower order. For every nuisance value `η ∈ H'` held fixed, with
`I_n` the information at `(ϑ₀, η)` in raw coordinates and `I^c_n` in the coordinates centred at `(1/d)log n`: the four conclusions
of `qucommute_truth_56d`. The constant `κ_J` does not depend on `η`. -/
theorem qucommute_noiseless_56d (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : EuclideanSpace ℝ (Fin d), R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D) (hdes : AssDesign D xd)
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : (interior K₂).Nonempty) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (xd n i) y ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (xd n j) (xd n k))
    {η : P2Vec r} (hη : η ∈ H') {CG : ℝ} (hF : (P.atEta_56d h hη).QuNearF3w Θ' γ CG)
    (hdiff : ∀ b, Differentiable ℝ fun ω => P.Dℓ P.ϑ0 η ω (Pi.single b 1)) :
    let Q := P.atEta_56d h hη
    let I := fun n => Q.Iβ (fun _ => 0) K xd hx n
    let Ic := fun n => Q.Iβ (fun n => Real.log n / d) K xd hx n
    Tendsto (fun n : ℕ => I n J J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    (∀ b, b ≠ J → Tendsto (fun n : ℕ => Ic n J b / Real.sqrt (Ic n J J * Ic n b b)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => P2effInfo (I n) J / Real.log n) atTop (𝓝 (kapN_56d d D A)) ∧
    Tendsto (fun n : ℕ => P2effInfo (I n) J / I n J J) atTop (𝓝 1) :=
  (P.atEta_56d h hη).qucommute_truth_56d K xd hx (NlBetaAss_52m.quTruth_at_56d P hd h hη hF hdiff) hd hJτ hJβ hγJ hγa hA
    (NlBetaAss_52m.lim_at_56d P h hη hA hlim) hD hfr hvol hKn hxD hdes hK₂ hfill hcs hsep

end MLEJets.NlBeta.NlBetaFamily

namespace MLEJets.Bridge.R56d

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m
  MLEJets.Part1Lower MLEJets.Bridge.R53v MLEJets.Bridge.R55g

local notation "E4" => EuclideanSpace ℝ (Fin 4)

lemma famWP_sdiff_56d (hd : 1 ≤ 4) : ∀ b, Differentiable ℝ fun ω : E4 =>
    (famWP (d := 4) hd).Dℓ (famWP (d := 4) hd).ϑ0 0 ω (Pi.single b 1) := by
  have h := famW_maternOn_star (d := 4) hd
  have h1 : ∀ ω : E4, (famW hd).Dℓ (famW hd).ϑ0 (famW hd).η0 ω = MaternNlBetaR52t.mDℓ (famW (d := 4) hd).ϑ0 ω := fun ω =>
    h.Dℓ_eq_52t h.mem0 (famW hd).η0 ω
  have hn : Differentiable ℝ fun ω : E4 => 1 + ‖ω‖ ^ 2 :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num)).const_add 1
  have hp : ∀ ω : E4, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => by positivity
  intro b
  have e : (fun ω : E4 => (famWP (d := 4) hd).Dℓ (famWP (d := 4) hd).ϑ0 0 ω (Pi.single b 1)) =
      fun ω => MaternNlBetaR52t.mDℓ (famW (d := 4) hd).ϑ0 ω (Pi.single b 1) := funext fun ω => by rw [← h1]; rfl
  rw [e]
  fin_cases b
  · have : (fun ω : E4 => MaternNlBetaR52t.mDℓ (famW (d := 4) hd).ϑ0 ω (Pi.single 0 1)) = fun _ => 1 :=
      funext fun ω => mDℓ_tau _ ω
    exact this ▸ differentiable_const _
  · have : (fun ω : E4 => MaternNlBetaR52t.mDℓ (famW (d := 4) hd).ϑ0 ω (Pi.single 1 1)) = fun ω => -4 * (1 + ‖ω‖ ^ 2)⁻¹ :=
      funext fun ω => by rw [mDℓ_a, famW_ϑ0]; norm_num [div_eq_mul_inv]
    exact this ▸ (hn.inv hp).const_mul _
  · have : (fun ω : E4 => MaternNlBetaR52t.mDℓ (famW (d := 4) hd).ϑ0 ω (Pi.single 2 1)) = fun ω => -Real.log (1 + ‖ω‖ ^ 2) :=
      funext fun ω => by rw [mDℓ_beta, famW_ϑ0]; norm_num
    exact this ▸ (hn.log hp).neg

set_option maxHeartbeats 2000000 in
/-- **Non-vacuity of the noiseless half** (`d = 4`, Matérn times a genuine nuisance factor, unknown `(τ, a, β)`; a design of `n`
points of `[0,1]⁴` for every `n`): with the nuisance fixed at any `η ∈ B(0,2)`, the efficient information about the range `a`,
over `log n`, tends to `κ_a > 0`. -/
theorem famWP_qucommute_nl_56d (hd : 1 ≤ 4) :
    0 < kapN_56d 4 (unitCube 4) 16 ∧ ∃ (c C : ℝ) (h : (famWP hd).NlBetaAss_52m (thWb 4) (thW 4) (closedBall 0 1)
        (ball 0 (2 * 1)) (((4 : ℕ) : ℝ) - 1 / 8) (((4 : ℕ) : ℝ) + 1) (fun _ => 2) ((4 : ℕ) : ℝ) (fun θ _ ω a => mD2ℓ θ ω a) c C)
      (x : ∀ n : ℕ, Fin n → E4) (hx : ∀ n, Function.Injective (x n)),
      ∀ η (hη : η ∈ ball (0 : P2Vec 1) (2 * 1)), Tendsto (fun n : ℕ =>
        P2effInfo (((famWP hd).atEta_56d h hη).Iβ (fun _ => 0) (fun n => n) x hx n) 1 / Real.log n) atTop
        (𝓝 (kapN_56d 4 (unitCube 4) 16)) := by
  obtain ⟨c, C, CG, h, hF3, -⟩ := famWP_inputs_53v (d := 4) le_rfl hd 1 one_pos
  have hvol : 0 < (volume (closure (unitCube 4))).toReal := by rw [unitCube_volume]; exact one_pos
  have hfr : volume (frontier (unitCube 4)) = 0 := unitCube_convex.addHaar_frontier volume
  obtain ⟨x, hx, hxD, hdes, hfill, hsep⟩ := exists_quasi_design_56d (d := 4) hd
  have hint : (interior (unitCube 4)).Nonempty :=
    ⟨_, interior_mono R55f.ball_sub_cube_55f (ball_subset_interior_closedBall (mem_ball_self (by norm_num)))⟩
  refine ⟨?_, c, C, h.base, x, hx, fun η hη => ?_⟩
  · have := Vd_pos (d := 4) (by norm_num)
    unfold kapN_56d; positivity
  · exact ((famWP hd).qucommute_noiseless_56d (fun n => n) x hx h.base hd
      (J := 1) (by show (1 : Fin 3) ≠ 0; decide) (by show (1 : Fin 3) ≠ 2; decide) (by norm_num)
      (fun a h1 h2 h3 => by
        have h2' : a ≠ (0 : Fin 3) := h2
        have h3' : a ≠ (2 : Fin 3) := h3
        exfalso; fin_cases a <;> simp_all) (A := 16) (by norm_num) (famWP_lim_55g hd) unitCube_bounded hfr hvol
      (fun n => rfl) hxD hdes hint hfill (by norm_num) hsep hη
      ⟨hF3.nonneg, hF3.diffs, hF3.gradβ, hF3.gradj⟩ (famWP_sdiff_56d hd)).2.2.1

/-- **`prop:qucommute`** (`supp/part1.tex` l.706), both halves.

| clause | declaration |
|---|---|
| with noise, both design classes of `prop:nlbeta`: `I_{n,JJ}/log n → κ_J d/(2β₀)`, decoupling (noise variance included), efficient information about `θ_J` with the other jet coordinates, the smoothness and the noise variance unknown, nuisance fixed at any `η ∈ H` | `NlBetaFamily.qucommute_design_55j` |
| without noise (`thm:designs`(ii) and `prop:quorders`, points `≥ c_sn^{-1/d}` apart), nuisance fixed at any `η ∈ H'`: `I_{n,JJ}/log n → κ_J`; decoupling in the centred coordinates; efficient information about `θ_J` with the other jet coordinates and the smoothness unknown over `log n → κ_J`; the same over `I_{n,JJ} → 1` | `NlBetaFamily.qucommute_noiseless_56d` |
| the same from the weaker hypotheses `AssQuTruth_56d` (`ass:nlbeta`(i)–(ii) and `ass:F`(iii) at one point) | `NlBetaFamily.qucommute_truth_56d` |
| non-vacuity with noise | `R55g.famWP_qucommute_55g` |
| non-vacuity without noise | `famWP_qucommute_nl_56d` |

`κ_J = |D|A|S^{d-1}|/(2d(2π)^d)` (`kapN_56d`, `|D̄| = |D|` as `|∂D| = 0`) is the constant of `thm:designs`(ii); with noise it is
multiplied by `d/(2β₀)` (`kapJ_55g`). The condition `2γ_a < d` for the coordinates `a ∉ {J, τ, β}` is that of
`prop:nlboundary` and of `thm:designs`(ii) ("provided they are of lower order"). -/
theorem prop_qucommute_paper_56d :
    (type_of% @NlBetaFamily.qucommute_design_55j) ∧ (type_of% @NlBetaFamily.qucommute_noiseless_56d) ∧
    (type_of% @NlBetaFamily.qucommute_truth_56d) ∧ (type_of% @famWP_qucommute_55g) ∧ (type_of% @famWP_qucommute_nl_56d) :=
  ⟨@NlBetaFamily.qucommute_design_55j, @NlBetaFamily.qucommute_noiseless_56d, @NlBetaFamily.qucommute_truth_56d,
    @famWP_qucommute_55g, @famWP_qucommute_nl_56d⟩

end MLEJets.Bridge.R56d
end
