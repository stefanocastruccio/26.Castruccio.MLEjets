import MLEJets.Bridge.P2CNuisStabGen_51p
import MLEJets.Bridge.K2r.W_NlBetaAffEnvKNat
import MLEJets.W.NlBetaAffLan

/-!
# `thm:part2`(c): stability in the nuisance (`thm:lk-main` (c1)–(c3)) at EVERY nuisance value

Paper: `sections/part2.tex` l.37–38 (thm:part2(c): "(a)(iii) and (b) hold with the smoothness estimated"; (b): "whatever
the value of the nuisance"); `supp/part2.tex` l.570–571 (`prop:nlbeta`(b): "the local asymptotic normality for
`ϑ^c` and `σ_ε²` with `Γₙ` and the stability in the nuisance on which they rest (Theorem thm:lk-main (a),
(c1)–(c3))"), l.556–557 (`d ≤ 3`: the range is a nuisance).

For the model of `thm:part2`(c) (`MLEJets.NlBetaW.affModelK`: the Matérn family `f = e^τ(a(η)+|ω|²)^{-b(β)}` with noise,
in centred coordinates `(τᶜ, β, σ_ε²)`, natural norming), on the designs of prop:nlorders (locations in a bounded `D`,
repeats allowed, fill distance `≤ CK^{-1/d}` on some `D₂` with nonempty interior), in `d ≤ 3`:

* `linkNlBeta_nuisDecayScore`: the paper's nuisance bounds (`ass:scorebounds`, integrated) hold at EVERY `η` with
  `γ' = 2` (`2γ' = 4 > d`);
* `affK_cdirSum_tendsto`: `cₙₐ = ∑ⱼ|cdirₙₐⱼ| → 0` (`Δₙ → 0`, `ΔₙᵦLₙ → 0`);
* **`affModelK_stab_eta_51p`**: for EVERY nuisance value `η`: `Γₙ(η) − Γₙ(η₀) → 0` (c1), `Zₙ(η) − Zₙ(η₀) → 0` in
  `P₀`-probability (c2) and in `P_{ϑ₀,η}`-probability, and mutual contiguity of `P_{ϑ₀,η}` and `P₀` (c3). The
  stability conjuncts of `P2LkMain.c`, previously only at `η = η₀` (`affFamilyK_nlbeta_b_nlorders_51m`), with no
  named input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

include ha in
/-- `|log(a(η)+|ω|²) − log(a(η₀)+|ω|²)| ≤ |a(η)−a(η₀)|/(min(a(η),a(η₀),1)/2)·(1+|ω|)^{-2}`. -/
lemma abs_log_aff_sub_le (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) :
    |Real.log (a η + ‖ω‖ ^ 2) - Real.log (a η0 + ‖ω‖ ^ 2)| ≤
      |a η - a η0| / (min (min (a η) (a η0)) 1 / 2) * GaussianLean.R1.wP 2 ω := by
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg _
  have hm0 : 0 < min (a η) (a η0) := lt_min (ha η) (ha η0)
  have hc : 0 < min (min (a η) (a η0)) 1 / 2 := by have := lt_min hm0 one_pos; positivity
  obtain ⟨hlo, -⟩ := sq_two_sided hm0 x hx
  have hu : 0 < a η + x ^ 2 := by have := ha η; positivity
  have hv : 0 < a η0 + x ^ 2 := by have := ha η0; positivity
  have hlog := abs_log_sub_log_le_div_min hu hv
  have hmin : min (min (a η) (a η0)) 1 / 2 * (1 + x) ^ 2 ≤ min (a η + x ^ 2) (a η0 + x ^ 2) := by
    refine hlo.trans ?_
    rw [min_add_add_right]
  have hw : GaussianLean.R1.wP 2 ω = ((1 + x) ^ 2)⁻¹ := by
    unfold GaussianLean.R1.wP
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hdiff : (a η + x ^ 2) - (a η0 + x ^ 2) = a η - a η0 := by ring
  rw [hdiff] at hlog
  rw [hw]
  calc |Real.log (a η + x ^ 2) - Real.log (a η0 + x ^ 2)|
      ≤ |a η - a η0| / min (a η + x ^ 2) (a η0 + x ^ 2) := hlog
    _ ≤ |a η - a η0| / (min (min (a η) (a η0)) 1 / 2 * (1 + x) ^ 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin
    _ = |a η - a η0| / (min (min (a η) (a η0)) 1 / 2) * ((1 + x) ^ 2)⁻¹ := by
        field_simp

/-- **The paper's nuisance bounds (`ass:scorebounds`, integrated) for the link Matérn family at EVERY `η`**, `γ' = 2`,
in `d ≤ 3`. -/
theorem linkNlBeta_nuisDecayScore (hd3 : d ≤ 3) (η : P2Vec r) :
    (linkNlBeta a B ha hdm hmβ τ0 η0).NuisDecayScore η 2
      ((|β0| + 1) * (|a η - a η0| / (min (min (a η) (a η0)) 1 / 2))) := by
  have hw0 : ∀ ω : EuclideanSpace ℝ (Fin d), 0 ≤ GaussianLean.R1.wP 2 ω := fun ω => by
    unfold GaussianLean.R1.wP; positivity
  have hC0 : 0 ≤ |a η - a η0| / (min (min (a η) (a η0)) 1 / 2) := by
    have := lt_min (lt_min (ha η) (ha η0)) one_pos; positivity
  refine ⟨by have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
             linarith, fun ω => ?_, fun ω j => ?_⟩
  · refine (linkNlBeta_nuisDecay a B ha hdm hmβ τ0 η0 η ω).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC0) (hw0 ω)
  · show |linkDEll a B ![τ0, β0] η ω (Pi.single j 1) - linkDEll a B ![τ0, β0] η0 ω (Pi.single j 1)| ≤ _
    rw [linkDEll_apply, linkDEll_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, B.D_self, one_mul]
    have hlog := abs_log_aff_sub_le a ha η0 η ω
    have hP : 0 ≤ (|β0| + 1) * (|a η - a η0| / (min (min (a η) (a η0)) 1 / 2)) * GaussianLean.R1.wP 2 ω :=
      mul_nonneg (mul_nonneg (by positivity) hC0) (hw0 ω)
    fin_cases j
    · simp [hP]
    · simp only [Fin.mk_one, Pi.single_eq_same, Fin.isValue]
      have e : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
      rw [e]
      have e2 : 0 - 1 * Real.log (a η + ‖ω‖ ^ 2) - (0 - 1 * Real.log (a η0 + ‖ω‖ ^ 2)) =
          -(Real.log (a η + ‖ω‖ ^ 2) - Real.log (a η0 + ‖ω‖ ^ 2)) := by ring
      rw [e2, abs_neg]
      refine hlog.trans ?_
      rw [mul_assoc]
      have h1 : 1 ≤ |β0| + 1 := by linarith [abs_nonneg β0]
      exact le_mul_of_one_le_left (mul_nonneg hC0 (hw0 ω)) h1

end MLEJets.NlBeta

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `cₙₐ = ∑ⱼ|cdirₙₐⱼ| ≤ |Δₙ₀| + |Δₙ₁|(1 + 2|Lₙ|)` for the two-coordinate jet `(τ, β)`. -/
lemma affK_cdirSum_le (B : SmLinkData βm β0) (L : ℕ → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (n : ℕ) (b : Fin (2 + 1)) :
    (linkNlBeta a B ha hdm hmβ τ0 η0).cdirSum L Δ n b ≤ |Δ n 0| + (|Δ n 1| + 2 * |Δ n 1 * L n|) := by
  have h0 : 0 ≤ |Δ n 0| := abs_nonneg _
  have h1 : 0 ≤ |Δ n 1| := abs_nonneg _
  have h2 : 0 ≤ |Δ n 1 * L n| := abs_nonneg _
  fin_cases b
  · simp [NlBetaFamily.cdirSum, NlBetaFamily.cdir, uncentreCLM_apply, MLEJets.Bridge.P1ScoreFamily.jetΔ,
      linkNlBeta, Fin.sum_univ_two]
    positivity
  · simp [NlBetaFamily.cdirSum, NlBetaFamily.cdir, uncentreCLM_apply, MLEJets.Bridge.P1ScoreFamily.jetΔ,
      linkNlBeta, Fin.sum_univ_two, abs_mul]
    nlinarith [abs_nonneg (L n)]
  · simp [NlBetaFamily.cdirSum]
    positivity

/-- **`cₙₐ → 0`** for the natural norming on prop:nlorders designs. -/
theorem affK_cdirSum_tendsto (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (b : Fin (2 + 1)) :
    Tendsto (fun n => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cdirSum L
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n b) atTop (𝓝 0) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hΔ := P.natΔ_pos L K xd σ0sq
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    trivial A hK hfill
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔj : ∀ j : Fin 2, Tendsto (fun n => Δ n (Fin.castSucc j)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero' (Eventually.of_forall fun n => (hΔ n _).le) ?_ (hlog j)
    filter_upwards [hlogT] with n hn
    have := hΔ n (Fin.castSucc j)
    nlinarith
  have hΔL : Tendsto (fun n => Δ n 1 * L n) atTop (𝓝 0) := by
    have h := hlog 1
    simp_rw [hL, Lsc]
    exact h
  have hlim : Tendsto (fun n => |Δ n 0| + (|Δ n 1| + 2 * |Δ n 1 * L n|)) atTop (𝓝 0) := by
    have h0 := (hΔj 0).abs
    have h1 := (hΔj 1).abs
    have h2 := hΔL.abs.const_mul 2
    simpa using h0.add (h1.add h2)
  exact squeeze_zero (fun n => P.cdirSum_nonneg L Δ n b) (fun n => affK_cdirSum_le a ha hdm hmβ τ0 η0 _ L Δ n b)
    hlim

/-- **`thm:part2`(c), stability in the nuisance (`thm:lk-main` (c1)–(c3)) at EVERY nuisance value, `d ≤ 3`**: for the
model of `thm:part2`(c) on prop:nlorders designs (locations in a bounded `D`, repeats allowed, fill distance
`≤ CK^{-1/d}` on some `D₂` with nonempty interior), every envelope constant `s ≥ 0` and every `η`:
`Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, and the data laws at `(ϑ₀,η)` and
`(ϑ₀,η₀)` are mutually contiguous. -/
theorem affModelK_stab_eta_51p (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (η : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hεb0 : 0 ≤ (2 * β0 - d) / 16 := by
    have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
    linarith
  have hR := affL2RepK_regL4 a ha hdm hmβ Wq τ0 η0 s L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hD hxD
    (affKap Δ L ((2 * β0 - d) / 16)) (fun n => affKap_nonneg Δ L hεb0 n) (fun n => affKap_le Δ L _ n)
  exact P.noisy_stab_eta L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ _ _ _ _ hd hD hxD
    (aff_Dr0 a ha hdm hmβ Wq τ0 η0 L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ)
    (affRepK_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill)
    hR (affK_cdirSum_tendsto a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill)
    (linkNlBeta_nuisDecayScore a Wq.data ha hdm hmβ τ0 η0 hd3 η)

end MLEJets.NlBetaW
