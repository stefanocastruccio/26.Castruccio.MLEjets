import MLEJets.Bridge.P1CorVerifyAll51n

/-!
# The paper's nuisance bounds (`ass:scorebounds`, nuisance clauses) and Step 1 of `thm:lk-main`(d) over `H`

`ass:nlbeta`(i) (supp/part2.tex l.545) requires "the nuisance satisfies the bounds of Section
`sec:nuggetlan` uniformly", i.e. the nuisance clauses of `ass:scorebounds` (supp/notation.tex l.33-37, read in the
form of `pa-eq:scores`, supp/part1.tex l.174): on `U × H'` (`H'` open convex containing `H`), `log f` is `C²` in the
parameters with `|∂_η log f| ≤ Cw_{γ'}`, `|∂²_η log f| ≤ Cw_{γ'}`, `|∂_a∂_η log f| ≤ Cm_aw_{γ'}`, and, at `ϑ₀` and
every `η ∈ H`, `ω ↦ ∂_η log f` is differentiable with gradient smaller by the factor `w₁`; `2γ' > d`
(supp/part1.tex l.190, l.214). 

* `QuNuisSB`: the nuisance clauses of `ass:scorebounds` on `Θ_c × H'`.
* `QuNuisSB.decay`: integrated along segments of `H'`, `|ℓ_{ϑ,η} − ℓ_{ϑ,η₀}| ≤ C_η D_H w_{γ'}` on `Θ_c × H`.
* **`lkKLMat_repQ_nuis`**: **Step 1 of the proof of `thm:lk-main`(d) over the whole nuisance set**:
  `𝒦ₙ(u,η) ≥ c|u|² − C₀` on `Uₙ × H` for the representation `repQ` with any `H`, from (F1) on `𝒰ₙ × H`, (K) at
  `η₀`, and the transfer `‖E_{u,η} − E_{u,η₀}‖²_HS ≤ ∫(r_{u,η} − r_{u,η₀})²dμ_T ≤ C` (the decaying nuisance bound,
  the density bound `D_n ≤ C₀` and `bₙ → 0`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The nuisance clauses of `ass:scorebounds`** (supp/notation.tex l.33-37; `pa-eq:scores`, supp/part1.tex
l.174), on `Θ_c × H'` with `H'` open and convex, `H ⊆ H'`: `η ↦ ℓ_{ϑ,η}(ω)` has derivative `D_ηℓ` with
`‖D_ηℓ‖ ≤ C_ηw_{γ'}`; `D_ηℓ` is differentiable in `η` (second derivative `D²_ηℓ`, `‖D²_ηℓ‖ ≤ C_ηw_{γ'}`) and in
`ϑ` (mixed derivative `D_{ϑη}ℓ`, `‖D_{ϑη}ℓ(eₐ)‖ ≤ C_ηmₐw_{γ'}`, `mₐ = 1` for `τ`, `β` in raw coordinates and
`mₐ = wₐ` otherwise), all continuous in `(ϑ,η)`, and `ℓ` jointly differentiable in `(ϑ,η)` with `D_ϑℓ`
continuous in `(ϑ,η)` (`C²` in the parameters); at `ϑ₀` and every `η ∈ H`, `ω ↦ D_ηℓ(ω)v` is differentiable
with gradient at most `C_η‖v‖w_{γ'}w₁`; and `2γ' > d`. -/
structure QuNuisSB (Θc : Set (Fin q → ℝ)) (H H' : Set (P2Vec r)) (w : Fin q → E → ℝ) (γ' Cη : ℝ)
    (Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ))
    (D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ))
    (Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)) : Prop where
  isOpen' : IsOpen H'
  conv' : Convex ℝ H'
  sub' : H ⊆ H'
  γ'_gt : (d : ℝ) < 2 * γ'
  dη : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun η' => P.ℓ θ η' ω) (Dη θ η ω) η
  dη_bd : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, ‖Dη θ η ω‖ ≤ Cη * GaussianLean.R1.wP γ' ω
  d2η : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun η' => Dη θ η' ω) (D2η θ η ω) η
  d2η_bd : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, ‖D2η θ η ω‖ ≤ Cη * GaussianLean.R1.wP γ' ω
  dθη : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun θ' => Dη θ' η ω) (Dθη θ η ω) θ
  dθη_bd : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω a,
    ‖Dθη θ η ω (Pi.single a 1)‖ ≤ Cη * ((if a = P.iτ ∨ a = P.iβ then 1 else w a ω) * GaussianLean.R1.wP γ' ω)
  cont : ∀ ω, ContinuousOn (fun p : (Fin q → ℝ) × P2Vec r => (Dη p.1 p.2 ω, D2η p.1 p.2 ω, Dθη p.1 p.2 ω))
    (Θc ×ˢ H')
  dj : ∀ θ ∈ Θc, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun p : (Fin q → ℝ) × P2Vec r => P.ℓ p.1 p.2 ω)
    ((P.Dℓ θ η ω).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
      (Dη θ η ω).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (θ, η)
  contD : ∀ ω, ContinuousOn (fun p : (Fin q → ℝ) × P2Vec r => P.Dℓ p.1 p.2 ω) (Θc ×ˢ H')
  gradω : ∀ η ∈ H, ∀ v : P2Vec r, Differentiable ℝ (fun ω => Dη P.ϑ0 η ω v) ∧
    ∀ ω, ‖fderiv ℝ (fun ω => Dη P.ϑ0 η ω v) ω‖ ≤ Cη * ‖v‖ * (GaussianLean.R1.wP γ' ω * GaussianLean.R1.wP 1 ω)

lemma wP_nonneg (γ : ℝ) (ω : E) : 0 ≤ GaussianLean.R1.wP γ ω := by unfold GaussianLean.R1.wP; positivity

lemma wP_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : GaussianLean.R1.wP γ ω ≤ 1 := by
  unfold GaussianLean.R1.wP
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

/-- **The decaying nuisance bound on `Θ_c × H`**: integrating `|∂_ηℓ| ≤ C_ηw_{γ'}` along the segment from `η₀` to
`η` in the convex `H'` gives `|ℓ_{ϑ,η} − ℓ_{ϑ,η₀}| ≤ C_ηD w_{γ'}` whenever `‖η − η₀‖ ≤ D` on `H ∋ η₀`. -/
theorem QuNuisSB.decay {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {w : Fin q → E → ℝ} {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (h : P.QuNuisSB Θc H H' w γ' Cη Dη D2η Dθη) (h0 : P.η0 ∈ H) {D : ℝ}
    (hD : ∀ η ∈ H, ‖η - P.η0‖ ≤ D) :
    ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ (Cη * D) * GaussianLean.R1.wP γ' ω := by
  intro θ hθ η hη ω
  have hmvt := h.conv'.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun η' => P.ℓ θ η' ω) (f' := fun η' => Dη θ η' ω) (C := Cη * GaussianLean.R1.wP γ' ω)
    (fun η' hη' => (h.dη θ hθ η' hη' ω).hasFDerivWithinAt) (fun η' hη' => h.dη_bd θ hθ η' hη' ω)
    (h.sub' h0) (h.sub' hη)
  rw [Real.norm_eq_abs] at hmvt
  have hC : 0 ≤ Cη * GaussianLean.R1.wP γ' ω := (norm_nonneg _).trans (h.dη_bd θ hθ _ (h.sub' h0) ω)
  calc _ ≤ Cη * GaussianLean.R1.wP γ' ω * ‖η - P.η0‖ := hmvt
    _ ≤ Cη * GaussianLean.R1.wP γ' ω * D := mul_le_mul_of_nonneg_left (hD η hη) hC
    _ = _ := by ring

/-- **The 51i/51k nuisance fields are consequences of `QuNuisSB`**: on `Θ_c × H`, `|ℓ_{ϑ,η} − ℓ_{ϑ,η'}| ≤ C_η‖η − η'‖`
(the field `nuis` of `QuFarB`) and, with `‖η − η₀‖ ≤ D` on `H`, `|ℓ_{ϑ₀,η} − ℓ_{ϑ₀,η₀}| ≤ C_ηD` (the field `nuis` of
`QuNearF`, if `ϑ₀ ∈ Θ_c`). -/
theorem QuNuisSB.lip {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {w : Fin q → E → ℝ} {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (h : P.QuNuisSB Θc H H' w γ' Cη Dη D2η Dθη) :
    ∀ θ ∈ Θc, ∀ η ∈ H, ∀ η' ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ Cη * ‖η - η'‖ := by
  intro θ hθ η hη η' hη' ω
  have hγ : 0 ≤ γ' := by have := h.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hb : ∀ x ∈ H', ‖Dη θ x ω‖ ≤ Cη := fun x hx => by
    have h1 := h.dη_bd θ hθ x hx ω
    have hC : 0 ≤ Cη * GaussianLean.R1.wP γ' ω := (norm_nonneg _).trans h1
    have hw0 : 0 < GaussianLean.R1.wP γ' ω := by unfold GaussianLean.R1.wP; positivity
    have hC' : 0 ≤ Cη := nonneg_of_mul_nonneg_left hC hw0
    exact h1.trans (mul_le_of_le_one_right hC' (wP_le_one hγ ω))
  have hmvt := h.conv'.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => P.ℓ θ x ω) (f' := fun x => Dη θ x ω) (C := Cη)
    (fun x hx => (h.dη θ hθ x hx ω).hasFDerivWithinAt) hb (h.sub' hη') (h.sub' hη)
  rw [Real.norm_eq_abs] at hmvt
  exact hmvt

/-- `|eᵗ − 1| ≤ e^{|t|}|t|`. -/
lemma abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
    have h1 := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- **The nuisance transfer in `L²(μ_T)`**: for `u ∈ 𝒰ₙ`, `η ∈ H` with `|ℓ_{ϑ,η} − ℓ_{ϑ,η₀}| ≤ K w_{γ'}` on `Θ_c`,
`bₙ ≤ b̄`, `4b̄ ≤ 2γ' − s`, `s > d` and `D_n ≤ C₀`: `(r_{u,η} − r_{u,η₀})²D_n` is integrable with integral at most
`C₀e^{2B₀}e^{2K}K²∫(1+|ω|)^{-s}`, `B₀ = (1+C_F)R + B_H`. -/
theorem int_rdiff_sq_le (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) (Wh : (P.p1CovC L Kd x Δ).Whitening) {K γ' s C₀ bbar : ℝ} (hK : 0 ≤ K)
    (hγ'0 : 0 ≤ γ') (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hs : (d : ℝ) < s) (hsb : 4 * bbar ≤ 2 * γ' - s) (hC₀ : 0 ≤ C₀)
    (hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀) (b : ℕ → ℝ) {n : ℕ} (hbn : b n ≤ bbar)
    {u : Fin q → ℝ} (hu : u ∈ P.calU L Δ Θc b n) {η : P2Vec r} (hη : η ∈ H) :
    Integrable (fun ω => ((P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω) ^ 2 *
      (P.p1CovC L Kd x Δ).gD n ω) ∧
    ∫ ω, ((P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω) ^ 2 *
      (P.p1CovC L Kd x Δ).gD n ω ≤
      C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-s)) := by
  set C := P.p1CovC L Kd x Δ
  obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hu hN.η0mem
  set θ := P.cptN L Δ n u
  have hθ : θ ∈ Θc := hu.1
  set B0 := Real.exp ((1 + CF) * RΘ + BH)
  set Kc := (B0 * (Real.exp K * K)) ^ 2
  have hint : Integrable fun ω : E => (1 + ‖ω‖) ^ (-s) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs)
  have hgD0 : ∀ ω, 0 ≤ C.gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  -- pointwise bound
  have hpt : ∀ ω : E, (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 ≤ Kc * (1 + ‖ω‖) ^ (-s) := by
    intro ω
    have hpos : (0 : ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    have e : C.rE n u η ω - C.rE n u P.η0 ω =
        (1 + C.rE n u P.η0 ω) * (Real.exp (P.ℓ θ η ω - P.ℓ θ P.η0 ω) - 1) := by
      have h1 := P.one_add_rE L Kd x Δ n u η ω
      have h2 := P.one_add_rE L Kd x Δ n u P.η0 ω
      have : C.rE n u η ω = (1 + C.rE n u P.η0 ω) * Real.exp (P.ℓ θ η ω - P.ℓ θ P.η0 ω) - 1 := by
        rw [h2, ← Real.exp_add]
        have : P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω + (P.ℓ θ η ω - P.ℓ θ P.η0 ω) =
            P.ℓ (P.cptN L Δ n u) η ω - P.ℓ P.ϑ0 P.η0 ω := by simp only [θ]; ring
        rw [this, ← h1]; ring
      rw [this]; ring
    have hr0 : 0 ≤ 1 + C.rE n u P.η0 ω := by rw [P.one_add_rE]; exact (Real.exp_pos _).le
    have hd := hdec θ hθ η hη ω
    have hw1 := wP_le_one hγ'0 ω
    have hw0 := wP_nonneg γ' ω
    have ht : |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K := hd.trans (mul_le_of_le_one_right hK hw1)
    have hexp : |Real.exp (P.ℓ θ η ω - P.ℓ θ P.η0 ω) - 1| ≤ Real.exp K * K * GaussianLean.R1.wP γ' ω := by
      refine (abs_exp_sub_one_le _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 ht) hd (abs_nonneg _) (Real.exp_pos _).le
    have hg : 1 + C.rE n u P.η0 ω ≤ B0 * (1 + ‖ω‖) ^ (2 * b n) := hgrow ω
    have habs : |C.rE n u η ω - C.rE n u P.η0 ω| ≤
        B0 * (Real.exp K * K) * ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) := by
      rw [e, abs_mul, abs_of_nonneg hr0]
      calc (1 + C.rE n u P.η0 ω) * |Real.exp (P.ℓ θ η ω - P.ℓ θ P.η0 ω) - 1|
          ≤ (B0 * (1 + ‖ω‖) ^ (2 * b n)) * (Real.exp K * K * GaussianLean.R1.wP γ' ω) :=
            mul_le_mul hg hexp (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hpow : ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 ≤ (1 + ‖ω‖) ^ (-s) := by
      unfold GaussianLean.R1.wP
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by push_cast; nlinarith)
    have hsq : (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 ≤
        (B0 * (Real.exp K * K)) ^ 2 * ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc _ ≤ _ := hsq
      _ ≤ Kc * (1 + ‖ω‖) ^ (-s) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  have hm : Measurable fun ω => (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 * C.gD n ω :=
    (((C.measurable_rE n u η).sub (C.measurable_rE n u P.η0)).pow_const 2).mul (C.measurable_gD n)
  have hdom : ∀ ω, (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 * C.gD n ω ≤ C₀ * (Kc * (1 + ‖ω‖) ^ (-s)) :=
    fun ω => by
      calc _ ≤ (Kc * (1 + ‖ω‖) ^ (-s)) * C₀ := mul_le_mul (hpt ω) (hgD n ω) (hgD0 ω) (by positivity)
        _ = _ := by ring
  have hi : Integrable fun ω => (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 * C.gD n ω := by
    refine ((hint.const_mul Kc).const_mul C₀).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgD0 ω))]
    exact hdom ω
  refine ⟨hi, ?_⟩
  calc ∫ ω, (C.rE n u η ω - C.rE n u P.η0 ω) ^ 2 * C.gD n ω
      ≤ ∫ ω : E, C₀ * (Kc * (1 + ‖ω‖) ^ (-s)) := integral_mono hi ((hint.const_mul Kc).const_mul C₀) hdom
    _ = C₀ * (Kc * ∫ ω : E, (1 + ‖ω‖) ^ (-s)) := by rw [integral_const_mul, integral_const_mul]

set_option hygiene false in
local notation "ΔQ" => NlBetaFamily.ΔP P L Kd x hx

set_option hygiene false in
local notation "CQ" => NlBetaFamily.p1CovC P L Kd x (NlBetaFamily.ΔP P L Kd x hx)

set_option hygiene false in
local notation "CDQ" => (NlBetaFamily.p1CovC P L Kd x (NlBetaFamily.ΔP P L Kd x hx)).toCovData hx
  (NlBetaFamily.p1CovC_pos P L Kd x (NlBetaFamily.ΔP P L Kd x hx)) (NlBetaFamily.DrC P L (NlBetaFamily.ΔP P L Kd x hx))

/-- **Step 1 of the proof of `thm:lk-main`(d) over the nuisance set** (`LkKLMat` for `repQ` with any `H`): under
(F1) on `𝒰ₙ × H'` and (K) at `η₀` (both in `AllHyp`), the decaying nuisance bound
`|ℓ_{ϑ,η} − ℓ_{ϑ,η₀}| ≤ Kw_{γ'}` on `Θ_c × H`, the density bound `D_n ≤ C₀` and `bₙ = 2C₀/max(Lₙ,1) ≤ b̄` eventually,
`4b̄ ≤ 2γ' − s`, `s > d`: `𝒦ₙ(u,η) ≥ c|u|² − C₀'` on `Uₙ × H'` for every admissible `(U,𝒰,H',H₁)`. Proof:
`𝒦 ≍ tr E²` by (F1) (`klPart_ge_of_eigen`, `klPart_le_of_eigen`), and
`tr E_{u,η}² ≥ ½tr E_{u,η₀}² − ∫(r_{u,η} − r_{u,η₀})²dμ_T` (`trace_sq_trunc`) with the last integral bounded
(`int_rdiff_sq_le`). -/
theorem lkKLMat_repQ_nuis (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 RΘ CF BH : ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {K γ' s bbar : ℝ} (hK : 0 ≤ K) (hγ'0 : 0 ≤ γ')
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hs : (d : ℝ) < s) (hsb : 4 * bbar ≤ 2 * γ' - s)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x (P.ΔP L Kd x hx)).DT n ω ≤ ENNReal.ofReal C₀)
    (hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ bbar) :
    LkKLMat ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))) := by
  intro U 𝒰 H' H₁ hA
  obtain ⟨hP, hF1, -, -, -, -, -, hN1, -, hKK, -⟩ := hA
  obtain ⟨c, C', hc, hF1'⟩ := hF1
  obtain ⟨cK, CK, hcK, hKev⟩ := hKK
  obtain ⟨CN, hN1'⟩ := hN1
  have hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n := hP.2.2.2.1
  have h0 : P.η0 ∈ H' := hP.2.2.2.2.2.2.1
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (CQ).gD n ω ≤ C₀ := fun n ω => (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  set Cd := C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-s)) with hCd
  set bb := max C' c with hbb
  have hb0 : 0 < bb := lt_of_lt_of_le hc (le_max_right _ _)
  set kl := 1 / (2 * (bb ^ 2 * (Real.sqrt c⁻¹ + 1) ^ 2)) with hkl
  set ku := 2 * (c ^ 2 * bb⁻¹) with hku
  have hkl0 : 0 < kl := by positivity
  have hku0 : 0 < ku := by positivity
  refine ⟨kl * cK * ku / 2, kl * CK * ku / 2 + kl * Cd, by positivity, ?_⟩
  filter_upwards [hhull, hF1', hKev, hN1', hb] with n hhn hFn hKn hNn hbn u hu η hη
  have hu' : u ∈ 𝒰 n := hhn (subset_cubeHull _ hu)
  obtain ⟨hcal, hηH⟩ := hNn u hu' η hη
  have hsp : ∀ η' ∈ H', ∀ i, c ≤ 1 + (P1CovData.Emat_isHermitian Wh n u η').eigenvalues i ∧
      1 + (P1CovData.Emat_isHermitian Wh n u η').eigenvalues i ≤ bb := fun η' hη' i =>
    ⟨(hFn u hu' η' hη' i).1, (hFn u hu' η' hη' i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (P1CovData.Emat_isHermitian Wh n u η) hc (hsp η hη)
  have hup := klPart_le_of_eigen (P1CovData.Emat_isHermitian Wh n u P.η0) hc (hsp P.η0 h0)
  have hW := P1CovData.l2Rep_whitens (C := CQ) (Wh := Wh) (P.DrC L ΔQ) (P.D2rN D2ℓ L ΔQ) 0
  have e1 : (CDQ).klM n u η = klPart (P1CovData.Emat Wh n u η) := (CDQ).klM_eq_klPart_l2Mat hW rfl n u η
  have e2 : (CDQ).klM n u P.η0 = klPart (P1CovData.Emat Wh n u P.η0) := (CDQ).klM_eq_klPart_l2Mat hW rfl n u P.η0
  rw [← e1] at hlow
  rw [← e2] at hup
  -- the nuisance transfer
  obtain ⟨hh2, hhb⟩ := P.int_rdiff_sq_le L Kd x ΔQ hN Wh hK hγ'0 hdec hs hsb hC₀ hgD (cutP (2 * C0) L) hbn
    hcal hηH
  have hgD0 : ∀ ω, 0 ≤ (CQ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
  have hgi : Integrable (fun ω => |(CQ).rE n u P.η0 ω| * (CQ).gD n ω) :=
    ((CQ).integrable_rE_mul_gD n u P.η0).norm.congr (Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgD0 ω)])
  have hhi : Integrable (fun ω => |(CQ).rE n u η ω - (CQ).rE n u P.η0 ω| * (CQ).gD n ω) :=
    (((CQ).integrable_rE_mul_gD n u η).sub ((CQ).integrable_rE_mul_gD n u P.η0)).norm.congr
      (Eventually.of_forall fun ω => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hgD0 ω)])
  have key := P1CovData.trace_sq_trunc Wh n (g := (CQ).rE n u P.η0)
    (h := fun ω => (CQ).rE n u η ω - (CQ).rE n u P.η0 ω) ((CQ).measurable_rE n u P.η0)
    (((CQ).measurable_rE n u η).sub ((CQ).measurable_rE n u P.η0)) hgi hhi hh2
  have e3 : (fun p : E × Fin 2 => (CQ).rE n u P.η0 p.1 + ((CQ).rE n u η p.1 - (CQ).rE n u P.η0 p.1)) =
      fun p => (CQ).rE n u η p.1 := funext fun p => by ring
  rw [e3] at key
  have key' : (1 / 2) * (P1CovData.Emat Wh n u P.η0 * P1CovData.Emat Wh n u P.η0).trace - Cd ≤
      (P1CovData.Emat Wh n u η * P1CovData.Emat Wh n u η).trace := by
    have := key
    simp only [P1CovData.Emat]
    linarith
  -- (K) at `η₀`
  have hKu : cK * ‖u‖ ^ 2 - CK ≤ (CDQ).klM n u P.η0 := (hKn u hu).2.trans_eq (CovData.toReal_klDiv_eq_klM CDQ n u)
  have hS₀ : cK * ‖u‖ ^ 2 - CK ≤ (P1CovData.Emat Wh n u P.η0 * P1CovData.Emat Wh n u P.η0).trace / ku :=
    hKu.trans hup
  rw [le_div_iff₀ hku0] at hS₀
  have hlow' : kl * (P1CovData.Emat Wh n u η * P1CovData.Emat Wh n u η).trace ≤ (CDQ).klM n u η := by
    rw [hkl, one_div, inv_mul_eq_div]; exact hlow
  have h1 : kl * ((P1CovData.Emat Wh n u P.η0 * P1CovData.Emat Wh n u P.η0).trace / 2 - Cd) ≤
      kl * (P1CovData.Emat Wh n u η * P1CovData.Emat Wh n u η).trace :=
    mul_le_mul_of_nonneg_left (by linarith) hkl0.le
  have h2 : kl * ((cK * ‖u‖ ^ 2 - CK) * ku / 2 - Cd) ≤
      kl * ((P1CovData.Emat Wh n u P.η0 * P1CovData.Emat Wh n u P.η0).trace / 2 - Cd) :=
    mul_le_mul_of_nonneg_left (by linarith) hkl0.le
  have e : kl * cK * ku / 2 * ‖u‖ ^ 2 - (kl * CK * ku / 2 + kl * Cd) =
      kl * ((cK * ‖u‖ ^ 2 - CK) * ku / 2 - Cd) := by ring
  rw [e]
  linarith

end NlBetaFamily

end MLEJets.NlBeta
