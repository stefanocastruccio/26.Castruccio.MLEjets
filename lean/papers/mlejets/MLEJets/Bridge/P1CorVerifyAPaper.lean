import MLEJets.Bridge.P1CorVerifyAMultiIdent
import MLEJets.Bridge.P1MainWitness
import MLEJets.Bridge.P1CorVerifyPeriodicScoreOsc

/-!
# `cor:verify`(a) in the paper's form: `τ` and any number of boundary coordinates, and the "`τ` only" case

Paper: `supp/part1.tex`, Corollary `cor:verify`(a) (l.247-253), Assumption `ass:L` (l.279-293), `thm:gdlan`(a)
(l.300-308, proof l.376-385), `lem:gdkl` (l.387-401), Example `ex:gdmatern` (l.321-326).

General:
* `box_nhds`, `box_proj`: a compact box `Θ = [lo, hi]` with `ϑ₀` in its interior is a neighbourhood of `ϑ₀`, and
  is stable under `ϑ ↦ (τ₀, θ)` (the hypothesis `hΘproj` of `cor_verify_a_multi_main1b_full` is derived from the
  paper's "`Θ` is a compact box containing `ϑ₀` in its interior", l.282).
* `osc_small_of_fderiv_le_far`, `hslow_of_gradLog`: the slow variation of `f₀` from the gradient bound of
  `ass:L`(i), `|∇_ω log f| ≤ C(1+|ω|)^{-1}` (l.285), needed only for `|ω| ≥ ρ₁`.

Paper-specific (`P : P1ScoreLocal' (q+1)`, coordinate `0` = `τ`, coordinates `j.succ` = `θ_j`, any `q ≥ 0`):
* **`cor_verify_a_paper`**: `cor:verify`(a) — `I_{n,ττ} = n/2`, `ΔₙIₙΔₙ → Γ = diag(1, Γ_𝒜)` with the paper's
  `Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `κ_j = |D̄|𝒜_jj/{2d(2π)^d}`, direction-dependent `σ_j` with
  `𝒜 = ∫_Sσσᵀ ≻ 0`; `ass:info`, `ass:ident` (the full `IdentAss`, including the uniformity clause `IdentUnif` and
  `H` compact convex with nonempty interior), and both clauses of `thm:main1`(b) (`genmle_paper_F5`: the expansion
  and minimax attainment of `ϑ̂` with the nuisance fixed or maximised jointly, and the convergence of `η̂` to the
  maximisers of the field likelihood ratio).
* `klG_ret_eq`: for the scale family, the divergence of `ass:ident` is exactly `(Kₙ/2)(e^t − 1 − t)`,
  `t = τ − τ₀`.
* **`cor_verify_a_tau_only`**: the "`τ` only" sentence of `cor:verify`(a) (l.252-253): no condition on the design
  (no `ass:design`): `I_n = n/2`, the divergence is `n` times a function of `τ − τ₀`, `ass:info`, `ass:ident` and
  `thm:main1`(b).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

/-! ### A compact box with `ϑ₀` in its interior -/

section Box

variable {p : ℕ}

/-- A box with `ϑ₀` strictly inside in every coordinate is a neighbourhood of `ϑ₀`. -/
lemma box_nhds {lo hi θ0 : Fin p → ℝ} (h : ∀ a, lo a < θ0 a ∧ θ0 a < hi a) : Icc lo hi ∈ 𝓝 θ0 := by
  rw [← Set.pi_univ_Icc]
  exact set_pi_mem_nhds Set.finite_univ fun a _ => Icc_mem_nhds (h a).1 (h a).2

lemma box_mem {lo hi θ0 : Fin p → ℝ} (h : ∀ a, lo a < θ0 a ∧ θ0 a < hi a) : θ0 ∈ Icc lo hi :=
  ⟨fun a => (h a).1.le, fun a => (h a).2.le⟩

/-- A box containing `ϑ₀` is stable under `ϑ ↦ (τ₀, θ)`. -/
lemma box_proj {q : ℕ} {lo hi θ0 : Fin (q + 1) → ℝ} (h0 : θ0 ∈ Icc lo hi) {ϑ : Fin (q + 1) → ℝ}
    (hϑ : ϑ ∈ Icc lo hi) : θ0 + P1ScoreFamily.bdir θ0 ϑ ∈ Icc lo hi := by
  have key : ∀ a, (θ0 + P1ScoreFamily.bdir θ0 ϑ) a = if a = 0 then θ0 a else ϑ a := fun a => by
    by_cases ha : a = 0
    · subst ha; simp [P1ScoreFamily.bdir]
    · simp [P1ScoreFamily.bdir, ha]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [key]; split_ifs
    · exact h0.1 a
    · exact hϑ.1 a
  · rw [key]; split_ifs
    · exact h0.2 a
    · exact hϑ.2 a

/-- The scale structure `f_ϑ = e^τg_θ` of `ass:L` (l.282) gives `ℓ(ϑ) = (τ − τ₀) + ℓ(τ₀, θ)` on a set stable under
`ϑ ↦ (τ₀, θ)`. -/
lemma hscale_of_factor {q : ℕ} {S : Set (Fin (q + 1) → ℝ)} {θ0 : Fin (q + 1) → ℝ} {ℓ : (Fin (q + 1) → ℝ) → ℝ}
    (G : (Fin q → ℝ) → ℝ) (hfac : ∀ ϑ ∈ S, ℓ ϑ = ϑ 0 + G (Fin.tail ϑ))
    (hproj : ∀ ϑ ∈ S, θ0 + P1ScoreFamily.bdir θ0 ϑ ∈ S) :
    ∀ ϑ ∈ S, ℓ ϑ = (ϑ 0 - θ0 0) + ℓ (θ0 + P1ScoreFamily.bdir θ0 ϑ) := by
  intro ϑ hϑ
  have ht : Fin.tail (θ0 + P1ScoreFamily.bdir θ0 ϑ) = Fin.tail ϑ := by
    funext j
    simp [Fin.tail, P1ScoreFamily.bdir, Fin.succ_ne_zero]
  have h0 : (θ0 + P1ScoreFamily.bdir θ0 ϑ) 0 = θ0 0 := by simp [P1ScoreFamily.bdir]
  rw [hfac ϑ hϑ, hfac _ (hproj ϑ hϑ), ht, h0]
  ring

end Box

/-! ### Slow variation from the gradient bound of `ass:L`(i) -/

section Slow

/-- **The oscillation tends to `0` at infinity under a gradient bound away from a ball**: if `u` is differentiable
with `‖∇u(x)‖ ≤ C/(1+‖x‖)` for `‖x‖ ≥ ρ₁`, then for every `R` and `ε > 0` there is `ρ` with `|u(ξ+ζ) − u(ξ)| ≤ ε`
for `‖ξ‖ ≥ ρ`, `‖ζ‖ ≤ R`. -/
theorem osc_small_of_fderiv_le_far {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : F → ℝ} {C ρ1 : ℝ}
    (hC : 0 ≤ C) (hd : ∀ x, ρ1 ≤ ‖x‖ → DifferentiableAt ℝ u x)
    (hb : ∀ x, ρ1 ≤ ‖x‖ → ‖fderiv ℝ u x‖ ≤ C / (1 + ‖x‖)) (R ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ ξ : F, ρ ≤ ‖ξ‖ → ∀ ζ : F, ‖ζ‖ ≤ R → |u (ξ + ζ) - u ξ| ≤ ε := by
  refine ⟨|R| + |ρ1| + C * |R| / ε, fun ξ hξ ζ hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hCR : 0 ≤ C * |R| / ε := by positivity
  have hρ1 := le_abs_self ρ1
  have hpos : 0 < 1 + ‖ξ‖ - ‖ζ‖ := by linarith [abs_nonneg ρ1]
  have hs : ∀ y ∈ Metric.closedBall ξ ‖ζ‖, ‖ξ‖ - ‖ζ‖ ≤ ‖y‖ := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le ξ y
    rw [norm_sub_rev] at this
    linarith
  have hfar : ∀ y ∈ Metric.closedBall ξ ‖ζ‖, ρ1 ≤ ‖y‖ := fun y hy => by
    have := hs y hy; linarith
  have hbd : ∀ y ∈ Metric.closedBall ξ ‖ζ‖, ‖fderiv ℝ u y‖ ≤ C / (1 + ‖ξ‖ - ‖ζ‖) := fun y hy =>
    (hb y (hfar y hy)).trans (div_le_div_of_nonneg_left hC hpos (by linarith [hs y hy]))
  have hmem : ξ + ζ ∈ Metric.closedBall ξ ‖ζ‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall ξ ‖ζ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hd y (hfar y hy)).hasFDerivAt.hasFDerivWithinAt) hbd
    (Metric.mem_closedBall_self (norm_nonneg ζ)) hmem
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hmv
  refine hmv.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h1 : C * ‖ζ‖ ≤ C * |R| := mul_le_mul_of_nonneg_left hR hC
  have h2 : C * |R| / ε * ε = C * |R| := div_mul_cancel₀ _ hε.ne'
  nlinarith [abs_nonneg ρ1]

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Slow variation of `f₀ = e^{ℓ₀}` from `|∇_ω ℓ₀| ≤ C(1+|ω|)^{-1}`** (`ass:L`(i), l.285; only needed for
`|ω| ≥ ρ₁`): for every `R` and `ε > 0`, `f₀(ω)/f₀(ω+ζ) ≤ 1+ε` for `|ζ| ≤ R` and `|ω|` large. -/
theorem hslow_of_gradLog {ℓ0 : E → ℝ} {C ρ1 : ℝ} (hC : 0 ≤ C) (hd : ∀ x, ρ1 ≤ ‖x‖ → DifferentiableAt ℝ ℓ0 x)
    (hb : ∀ x, ρ1 ≤ ‖x‖ → ‖fderiv ℝ ℓ0 x‖ ≤ C / (1 + ‖x‖)) :
    ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (ℓ0 ω) / Real.exp (ℓ0 (ω + ζ)) ≤ 1 + ε := by
  intro R _ ε hε
  obtain ⟨ρ, hρ⟩ := osc_small_of_fderiv_le_far hC hd hb R (Real.log (1 + ε)) (Real.log_pos (by linarith))
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  have H := hρ ω hω ζ hζ
  rw [← Real.exp_sub]
  calc Real.exp (ℓ0 ω - ℓ0 (ω + ζ)) ≤ Real.exp (Real.log (1 + ε)) :=
        Real.exp_le_exp.2 (by linarith [neg_abs_le (ℓ0 (ω + ζ) - ℓ0 ω)])
    _ = 1 + ε := Real.exp_log (by linarith)

end Slow

end MLEJets.Bridge

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(a), in the paper's form** (`supp/part1.tex` l.247-253), on the concrete Part 1 model of
`genmle_paper_F5` (the `retΘ` extension of `P : P1ScoreLocal' (q+1)` on `Θ'×H'`, `Θ' = P.U`; designs `T_{n+1}`):
coordinate `0` is `τ`, coordinates `j.succ` are the `q ≥ 0` boundary coordinates `θ_j`.

Hypotheses, each a paper assumption:
* `Θ = [lo, hi]` a compact box with `ϑ₀` in its interior, `Θ ⊆ Θ' = P.U` (open convex) — `ass:L`, l.282;
* `P : P1ScoreLocal'`, `hC2` — `ass:A`–`ass:B` with unfolded symbols on `Θ'×H'`, uniform in `η`, `log f` `C²`
  (`ass:L`(i)–(ii), l.285-288, and the nuisance clause of `cor:verify`(a), l.249-251);
* `G`, `hfac` — `f_ϑ = e^τ g_θ` (`ass:L`, l.282), at `η₀` (`log g_θ = G θ`);
* `hu`, `hγ0`, `hγ` — `s_τ = 1`, `τ` of order `0`, `θ_j` of the boundary order `d/2` (`ass:L`(ii), l.287);
* `hdiff`, `hgrad` — `|∇_ω ∂_j log g| ≤ C(1+|ω|)^{-d/2-1}` at `ϑ₀` (`ass:L`(ii), l.287);
* `hℓd`, `hℓb` — `|∇_ω log f| ≤ C(1+|ω|)^{-1}` at `ϑ₀`, for `|ω| ≥ ρ₁` (`ass:L`(i), l.285, asks it for all `ω`);
* `σ`, `hσm`, `hσb`, `hlim`, `hA` — `s_j = σ_j(ω̂)|ω|^{-d/2} + o(|ω|^{-d/2})`, `𝒜 = ∫_Sσσᵀ ≻ 0` (`ass:L`(iii),
  l.289-290; `σ_j` bounded measurable, weaker than continuous on `S^{d-1}`);
* `hD`, `hfr`, `hvol`, `hxD`, `hx`, `hdes` — `n` distinct points of the bounded domain `D` (`supp/notation.tex`
  l.24), `ass:design`;
* `hH`, `hHR`, `hHc`, `hHv`, `hη₀`, `hint` — `H ⊂ H'` compact convex with nonempty interior (l.251).
`ass:L`(iv) is not assumed: it is not needed (`P1CorVerifyIdent`, route via the Taylor expansion).

Conclusions: `I_{n,ττ} = n/2`; `ΔₙIₙΔₙ → Γ` entrywise with the paper's `Δₙ = gdlanDelta c_D 𝒜 n`
(`diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `κ_j = c_D𝒜_jj/2 = |D̄|𝒜_jj/{2d(2π)^d}`) and
`Γ = gdlanGamma 𝒜 = diag(1, 𝒜_jk/(𝒜_jj𝒜_kk)^{1/2})`, the same for every design (`Iₙ` the information of the data
`(Y(t))_{t∈Tₙ}` at the truth, `Tₙ = x n`); `ass:info`; `ass:ident` (the full `IdentAss`); and `thm:main1`(b)
(both clauses of `genmle_paper_F5`). -/
theorem cor_verify_a_paper (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    (∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
    (∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q a) *
          Pe.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] AsymptoticStats.fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧ MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := q + 1) Pe.μ0 (fun n => x (n + 1)) Lc H S) := by
  intro Pe M cD
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hΘproj : ∀ ϑ ∈ Icc lo hi, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Icc lo hi :=
    fun ϑ hϑ => box_proj (box_mem hbox) hϑ
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hscale : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω := fun ϑ hϑ ω =>
    hscale_of_factor (ℓ := fun ϑ => P.ℓ ϑ P.η0 ω) (fun t => G t ω) (fun ϑ hϑ => hfac ϑ hϑ ω) hΘproj ϑ hϑ
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcD : 0 < cD := by positivity
  have hmain := Pe.cor_verify_a_multi hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) (Icc lo hi) Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  obtain ⟨hττ, hconv, -⟩ := hmain
  have hinfo : InfoAss M :=
    Pe.infoAss_gdlanDelta hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) 1 (fun n => rfl) hγ0' hγ'
      hcD hA (Part1Lower.gramDir_symm σ) (fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)) _ Dset _ _ _ _
  have hid : IdentAss M H := P.identAss_ret_multi hR hd hx hΘc hΘcv hΘU hΘ hD hfr hvol hxD hdes hu hγ hdiff hgrad
    hσm hσb hlim hA hslow hΘproj hscale hH hHR hHc hHv hη₀ hint
  have hγd : ∀ a : Fin (q + 1), 2 * P.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ j]; linarith
  have h := genmle_paper_F5 P hR (K := fun n => n + 1) (x := fun n => x (n + 1)) (fun n => hx (n + 1))
    (Dset := Dset) hΘc hΘcv hΘU hΘ hC2 hD (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_add_atTop_nat 1) hγd hinfo hid hH hHR hηs
  exact ⟨hττ, hconv, hinfo, hid, h.1, h.2⟩

end MLEJets.Bridge.P1ScoreLocal'

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The divergence of `ass:ident` for the scale family, exactly**: if `f_{ϑ,η₀} = e^{τ-τ₀}f₀` on `Θ ⊆ W`, then
for `u ∈ Uₙ = Δₙ⁻¹(Θ-ϑ₀)`, `kl₁ = KL(P_{ϑ,η₀} ‖ P₀) = (Kₙ/2)(e^t - 1 - t)`, `t = τ - τ₀` (`ϑ = ϑ₀ + Δₙu`): `Kₙ`
times a function of `τ - τ₀` (`cor:verify`(a), l.253). -/
theorem klG_ret_eq (P : P1ScoreLocal' 1 N d) (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin 1 → ℝ)}
    (hΘW : Θ ⊆ D.W) (hscale : ∀ θ ∈ Θ, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω) (n : ℕ)
    (u : Fin 1 → ℝ) (hu' : u ∈ (D.extend R hR).locSet ((D.extend R hR).Δn K x hx) Θ n) :
    P1ScoreFamily.klG (D.extend R hR) K x hx n u =
      (K n : ℝ) / 2 * (Real.exp (p3Loc P.θ0 ((D.extend R hR).Δn K x hx n) u 0 - P.θ0 0) - 1 -
        (p3Loc P.θ0 ((D.extend R hR).Δn K x hx n) u 0 - P.θ0 0)) := by
  set Pe := D.extend R hR
  set θ := p3Loc Pe.θ0 (Pe.Δn K x hx n) u with hθ
  have hθΘ : θ ∈ Θ := hu'
  have hη : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  set t := θ 0 - P.θ0 0 with ht
  have hSig : (Pe.cov K x (Pe.Δn K x hx)).Sig n u (Pe.cov K x (Pe.Δn K x hx)).η0 =
      Real.exp t • (Pe.cov K x (Pe.Δn K x hx)).Sig n 0 (Pe.cov K x (Pe.Δn K x hx)).η0 := by
    simp only [P1CovData.Sig, P1ScoreFamily.cov, p3Loc_zero]
    refine Eq.trans ?_ (specCov_const_mul (μ := volume) (x n) (Real.exp t) _)
    congr 1; funext ω
    show Real.exp (D.ℓe R θ P.η0 ω) = Real.exp t * Real.exp (D.ℓe R P.θ0 P.η0 ω)
    have h1 : D.ℓe R θ P.η0 ω = P.ℓ θ P.η0 ω := D.ℓe_eq R hR (hΘW hθΘ) hη ω
    have h2 : D.ℓe R P.θ0 P.η0 ω = P.ℓ P.θ0 P.η0 ω := D.ℓe_eq R hR D.θ0_mem hη ω
    rw [h1, h2, hscale θ hθΘ, Real.exp_add]
  have hpd := (((Pe.cov K x (Pe.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (Pe.DrE (Pe.Δn K x hx)))).Sig_pd n 0 P.η0
  unfold P1ScoreFamily.klG
  rw [hSig]
  exact klDiv_multivariateGaussian_exp_smul _ hpd t

set_option maxHeartbeats 4000000 in
/-- **`cor:verify`(a), the case "`τ` is the only jet coordinate"** (`supp/part1.tex` l.252-253: "If `τ` is the only
jet coordinate, no condition on the design is needed: `Iₙ = n/2`, and the divergence of Assumption `ass:ident` is `n`
times a function of `τ − τ₀`"), on the concrete Part 1 model of `genmle_paper_F5` (`retΘ` extension of
`P : P1ScoreLocal' 1`, designs `T_{n+1}`). Hypotheses: `Θ = [lo, hi]` a compact interval with `τ₀` inside,
`Θ ⊆ Θ' = P.U`; `P`, `hC2` (`ass:L`(i) with the nuisance, `C²`); `g`, `hfac`: `f_{τ,η₀} = e^τ e^g` (`ass:L`,
`f = e^τg`, l.282); `hu`, `hγ0` (`s_τ = 1`, order `0`); `n` distinct points of the bounded `D` — **no `ass:design`**;
`H ⊂ H'` compact convex with nonempty interior. Conclusions: `Iₙ = n/2` for every design; the divergence is
`(Kₙ/2)(e^t − 1 − t)`, `t = τ − τ₀`; `ass:info`; `ass:ident`; `thm:main1`(b) (both clauses of `genmle_paper_F5`). -/
theorem cor_verify_a_tau_only (P : P1ScoreLocal' 1 N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin 1 → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (g : E → ℝ) (hfac : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = θ 0 + g ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    (∀ n, Pe.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
    (∀ n, ∀ u ∈ M.Uθ n, P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) n u =
      ((n + 1 : ℕ) : ℝ) / 2 * (Real.exp (p3Loc P.θ0 (M.Δ n) u 0 - P.θ0 0) - 1 - (p3Loc P.θ0 (M.Δ n) u 0 - P.θ0 0))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] AsymptoticStats.fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧ MLEJets.FieldRegular Lc H ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → P1FieldEtaConv (q := 1) Pe.μ0 (fun n => x (n + 1)) Lc H S) := by
  intro Pe M
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hscale : ∀ θ ∈ Icc lo hi, ∀ ω, P.ℓ θ P.η0 ω = (θ 0 - P.θ0 0) + P.ℓ P.θ0 P.η0 ω := fun θ hθ ω => by
    rw [hfac θ hθ, hfac _ (box_mem hbox)]; ring
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hΘW : Icc lo hi ⊆ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  obtain ⟨T, -, hT⟩ := coord_bound_of_compact_q hΘc P.θ0
  have hu' : ∀ ω, Pe.sc 0 ω = 1 := fun ω => P.Dℓ_ret_truth Dr hR ω hu
  have hinfo : InfoAss M := P.infoAss_unit_ret Dr hR (fun n => hx (n + 1)) hγ0 hu (fun n => Nat.le_add_left 1 n)
  have hid : IdentAss M H := P.identAss_ret Dr hR (fun n => hx (n + 1)) hu (fun n => Nat.le_add_left 1 n) hΘW
    hscale (fun θ hθ => hT θ hθ 0) (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀ hint
  have hγd : ∀ a : Fin 1, 2 * P.γ a ≤ d := fun a => by
    rw [Subsingleton.elim a 0, hγ0, mul_zero]; exact Nat.cast_nonneg d
  have h := genmle_paper_F5 P hR (K := fun n => n + 1) (x := fun n => x (n + 1)) (fun n => hx (n + 1))
    (Dset := Dset) hΘc hΘcv hΘU hΘ hC2 hD (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_add_atTop_nat 1) hγd hinfo hid hH hHR hηs
  refine ⟨fun n => ?_, fun n u hu'' => P.klG_ret_eq Dr hR (fun n => hx (n + 1)) hΘW hscale n u hu'', hinfo, hid,
    h.1, h.2⟩
  have := Pe.Iθ_self_of_unit (fun n => n) x hx n (a := 0) hu'
  simpa using this

end MLEJets.Bridge.P1ScoreLocal'
