import MLEJets.DesignsPaperF4
import MLEJets.MaternGenD
import MLEJets.LowerPaper

/-!
# Main-text `thm:designs`: any model, and the genuine Fisher information

* `hasDerivAt_line_loc`, `hasDerivAt_Sig_loc`: `Σ'ₐ = ∂_{u_a}Σₙ(u,η₀)|_{u=0}` from the `C¹` regularity of `u ↦ f_u/f₀`
  on a ball `‖u‖ < δ` around `θ₀` and a domination on the lines `te_a`, `|t| < δ` (the local form of
  `Bridge.P1CovData.hasDerivAt_Sig`; `CovData.IsDeriv` at `η₀`).
* `dom_of_logScore`: `ass:score`(a) on the neighbourhood (`|∂_{u_a} log f_u| ≤ C_s` on the lines) gives the domination
  `|∂_{u_a}r_u|f₀ ≤ C_s e^{C_sδ}f₀`.
* `infoField_zero_loc`: then the Fisher information field `Iₙ(0,η₀) = E[sc scᵀ]` equals `½tr(Σ⁻¹Σ'Σ⁻¹Σ')`.
* **`designs_paper_F5`**: `thm:designs` (i)–(iii) for ANY model under the paper's assumptions: clauses (i) and (ii)
  carry no boundary coordinate; the clauses about a term `θ_J` of the boundary order (`I^eff`, (iii)) are stated
  for every such `J`, with their own premises. Every information clause is stated for `½tr(Σ⁻¹Σ'Σ⁻¹Σ')` and for the
  Fisher information field.
* **`designs_matern_F5`** (`d = 4`, boundary order) and **`designs_matern_F5_six`** (`d = 6`: the range coordinate
  has intermediate order `γ = 2 < 3 = d/2`, so `(I_n)_{00} ≤ C n^{1/3}` and `log (I_n)_{00}/log n → 1/3`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1 GaussianLean.Taper Metric
open scoped Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The line derivative of `t ↦ f_{te_a}` from the `C¹` regularity of `u ↦ f_u/f₀ − 1` on `‖u‖ < δ`. -/
lemma hasDerivAt_line_loc (C : Bridge.P1CovData q N d)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) {δ : ℝ}
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δ → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (DrE n u C.η0 ω) u)
    (n : ℕ) (a : Fin q) (ω : E) {t : ℝ} (ht : |t| < δ) :
    HasDerivAt (fun s : ℝ => C.F n (s • Pi.single a 1) C.η0 ω)
      (DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1) * C.f0 ω) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • (Pi.single a 1 : Fin q → ℝ)) (Pi.single a 1) t := by
    simpa using (hasDerivAt_id t).smul_const (Pi.single a (1 : ℝ) : Fin q → ℝ)
  have h2 := (hC1 n (t • Pi.single a 1) (by rw [norm_smul_single]; exact ht) ω).comp_hasDerivAt t h1
  have h3 := (h2.add_const 1).mul_const (C.f0 ω)
  have he : (fun s : ℝ => C.F n (s • Pi.single a 1) C.η0 ω) =
      fun s => ((C.F n (s • Pi.single a 1) C.η0 ω / C.f0 ω - 1) + 1) * C.f0 ω := by
    funext s; rw [sub_add_cancel, div_mul_cancel₀ _ (C.f0_pos ω).ne']
  rw [he]; exact h3

/-- **`Σ' = ∂Σ` at `η₀`, local form**: `C¹` of `u ↦ f_u/f₀` on `‖u‖ < δ` and a domination on the lines `te_a`,
`|t| < δ`, give `∂_{u_a}Σₙ(u,η₀)|_{u=0} = specCov(f₀∂_{u_a}r_{0,η₀})`. -/
theorem hasDerivAt_Sig_loc (C : Bridge.P1CovData q N d)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δ → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (DrE n u C.η0 ω) u)
    {n : ℕ} {a : Fin q} (hdr0 : Measurable fun ω => DrE n 0 C.η0 ω (Pi.single a 1))
    {b : E → ℝ} (hb : Integrable b)
    (hdom : ∀ ω (t : ℝ), |t| < δ → |DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤ b ω) :
    HasDerivAt (fun t : ℝ => C.Sig n (t • Pi.single a 1) C.η0) (C.dSigE DrE n C.η0 a) 0 := by
  have hz : ((0 : ℝ) • (Pi.single a 1 : Fin q → ℝ)) = 0 := zero_smul _ _
  show HasDerivAt (fun t : ℝ => specCov volume (C.x n) (C.F n (t • Pi.single a 1) C.η0))
    (specCov volume (C.x n) (fun ω => DrE n 0 C.η0 ω (Pi.single a 1) * C.f0 ω)) 0
  refine hasDerivAt_specCov (C.x n) (w := fun t => C.F n (t • Pi.single a 1) C.η0) (b := b) hδ
    (fun t _ => (C.F_meas n _ C.η0).aestronglyMeasurable) (C.F_int n _ C.η0)
    (hdr0.mul C.f0_meas).aestronglyMeasurable hb (ae_of_all _ fun ω t ht => ?_)
    (ae_of_all _ fun ω => ?_)
  · have := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => C.F n (s • Pi.single a 1) C.η0 ω)
      (fun s hs => (hasDerivAt_line_loc C DrE hC1 n a ω
        (by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hs)).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]
        exact hdom ω s (by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hs))
      (Metric.mem_ball_self hδ) ht
    simpa [Real.norm_eq_abs] using this
  · have := hasDerivAt_line_loc C DrE hC1 n a ω (t := 0) (by rw [abs_zero]; exact hδ)
    rw [hz] at this
    exact this

/-- **`ass:score`(a) on the neighbourhood gives the domination**: if `|∂_{u_a} log f_u| ≤ C_s` on the lines `te_a`,
`|t| < δ` (i.e. `|∂_{u_a}r_u|f₀ ≤ C_s f_u`), then `|∂_{u_a}r_u|f₀ ≤ C_s e^{C_sδ}f₀` there. -/
theorem dom_of_logScore (C : Bridge.P1CovData q N d) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) {δ : ℝ}
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δ → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (DrE n u C.η0 ω) u)
    {Cs : ℝ} (hscb : ∀ n a (t : ℝ), |t| < δ → ∀ ω,
      |DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤ Cs * C.F n (t • Pi.single a 1) C.η0 ω) :
    ∀ n a ω (t : ℝ), |t| < δ →
      |DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤ Cs * Real.exp (Cs * δ) * C.f0 ω := by
  intro n a ω t ht
  have hFp := hpos n (t • Pi.single a 1) C.η0 ω
  have hCs : 0 ≤ Cs := by
    have h := (mul_nonneg (abs_nonneg _) (C.f0_pos ω).le).trans (hscb n a t ht ω)
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hFp]
  have hle := fCurve_le_exp C a hpos (abs_nonneg t)
    (Fd := fun n x ω => DrE n (x • Pi.single a 1) C.η0 ω (Pi.single a 1) * C.f0 ω)
    (fun n x hx ω => hasDerivAt_line_loc C DrE hC1 n a ω (lt_of_le_of_lt hx ht))
    (Cs := Cs) (fun n x hx ω => by
      have hF := hpos n (x • Pi.single a 1) C.η0 ω
      show |DrE n (x • Pi.single a 1) C.η0 ω (Pi.single a 1) * C.f0 ω / C.F n (x • Pi.single a 1) C.η0 ω| ≤ Cs
      rw [abs_div, abs_mul, abs_of_pos (C.f0_pos ω), abs_of_pos hF, div_le_iff₀ hF]
      exact hscb n a x (lt_of_le_of_lt hx ht) ω) n t le_rfl ω
  have hle' : C.F n (t • Pi.single a 1) C.η0 ω ≤ Real.exp (Cs * |t|) * C.f0 ω := hle
  have hexp : Real.exp (Cs * |t|) ≤ Real.exp (Cs * δ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.le hCs)
  calc |DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤ Cs * C.F n (t • Pi.single a 1) C.η0 ω :=
        hscb n a t ht ω
    _ ≤ Cs * (Real.exp (Cs * δ) * C.f0 ω) :=
        mul_le_mul_of_nonneg_left (hle'.trans (mul_le_mul_of_nonneg_right hexp (C.f0_pos ω).le)) hCs
    _ = Cs * Real.exp (Cs * δ) * C.f0 ω := by ring

/-- With `Σ' = ∂Σ` at `(0, η₀)`, the Fisher information field `Iₙ(0,η₀) = E[sc scᵀ]` is `½tr(Σ⁻¹Σ'Σ⁻¹Σ')`. -/
lemma infoField_zero_loc (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ)
    (h : ∀ a, HasDerivAt (fun t : ℝ => (C.toCovData hx hpos DrE).Sig n (t • Pi.single a 1) C.η0)
      ((C.toCovData hx hpos DrE).dSig n C.η0 a) 0) :
    (C.toCovData hx hpos DrE).infoField n 0 C.η0 = (C.toCovData hx hpos DrE).info n C.η0 := by
  rw [(C.toCovData hx hpos DrE).infoField_eq n 0 C.η0 ((C.toCovData hx hpos DrE).dSig n C.η0)
    fun a => by simpa only [zero_add] using h a]
  rfl

/-! ## The main-text theorem -/

set_option maxHeartbeats 4000000 in
/-- **Main-text `thm:designs` (i)–(iii), any model, for the genuine Fisher information.**
Global hypotheses (no boundary coordinate): the conditions of Section `setting` — `hE`, `hFeven` (`ass:ellip`);
`hS`, `hsD` (`ass:score`(a) at the truth and `ass:regjet`); `hC1`, `hscb` (`ass:score`(a) on the neighbourhood
`‖u‖ < δ_U` of `θ₀`: `u ↦ f_u` is `C¹`, with derivative symbols `DrE`, and `|∂_{u_a} log f_u| ≤ C_s` on the lines
`te_a`); "any design of `n` points in `D`" (`hD`, `hfr`, `hvol`, `hx`, `hKn`, `hxD`); the leading term `τ`
(`s_τ ≡ 1`). Writing `I = C.toCovData hx hpos DrE`:
* `Σ' = ∂Σ` at `θ₀` and `Iₙ(0,η₀) = E[sc scᵀ] = ½tr(Σ⁻¹Σ'Σ⁻¹Σ')`;
* (i) `(I_n)_{ττ} = n/2`;
* (ii) every `b` with `γ_b < d/2`, any design: `(I_n)_{bb} ≤ C_u n^{1-2γ_b/d}`; every `j` with `γ_j = d/2`, any
  design: `(I_n)_{jj} ≤ (κ_j + ε) log n` eventually; under `ass:design`: `log (I_n)_{bb}/log n → 1 - 2γ_b/d`,
  `(I_n)_{jj}/log n → κ_j`;
* for every `J` with `γ_J = d/2`: (ii) with the other terms estimated, provided they are of lower order and cannot
  be confused with `θ_J` asymptotically, under `ass:design`: `I^eff_n(θ_J)/log n → κ_J`; (iii) under the
  uniformity clause on the curve `θ₀ + xe_J` (`hFd`, `hU`), the minimax bound `1/(κ_J log n)` on the submodel and on
  the full model.
Every information clause holds both for `½tr(Σ⁻¹Σ'Σ⁻¹Σ')` and for the Fisher information field. -/
theorem designs_paper_F5 (hd : 0 < d) {s : Fin q → E → ℝ} {γ Acoef : Fin q → ℝ}
    (C : Bridge.P1CovData q N d) {β : ℝ} (hE : AssEllipP d C.f0 β) (hS : AssScoreRegjet d q C.f0 s γ Acoef)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {δU Cs : ℝ} (hδU : 0 < δU)
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δU → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (DrE n u C.η0 ω) u)
    (hscb : ∀ n a (t : ℝ), |t| < δU → ∀ ω,
      |DrE n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤ Cs * C.F n (t • Pi.single a 1) C.η0 ω)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1) :
    let I := C.toCovData hx hpos DrE
    -- `Σ' = ∂Σ` at `θ₀`; the Fisher information field
    (∀ n a, HasDerivAt (fun t : ℝ => I.Sig n (t • Pi.single a 1) C.η0) (I.dSig n C.η0 a) 0) ∧
    (∀ n, I.infoField n 0 C.η0 = I.info n C.η0) ∧
    -- (i)
    (∀ n, I.info n C.η0 τ τ = (n : ℝ) / 2 ∧ I.infoField n 0 C.η0 τ τ = (n : ℝ) / 2) ∧
    -- (ii), below the boundary order, any design
    (∀ b, γ b < (d : ℝ) / 2 → ∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n →
      I.info n C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d) ∧
      I.infoField n 0 C.η0 b b ≤ Cu * (n : ℝ) ^ (1 - 2 * γ b / d)) ∧
    -- (ii), at the boundary order, any design
    (∀ j, γ j = (d : ℝ) / 2 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      I.info n C.η0 j j ≤
        ((volume (closure D)).toReal * Acoef j * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n ∧
      I.infoField n 0 C.η0 j j ≤
        ((volume (closure D)).toReal * Acoef j * Vd d / (2 * d * (2 * Real.pi) ^ d) + ε) * Real.log n) ∧
    -- (ii), below the boundary order, designs without large gaps
    (AssDesign D C.x → ∀ b, γ b < (d : ℝ) / 2 →
      Tendsto (fun n : ℕ => Real.log (I.info n C.η0 b b) / Real.log n) atTop (𝓝 (1 - 2 * γ b / d)) ∧
      Tendsto (fun n : ℕ => Real.log (I.infoField n 0 C.η0 b b) / Real.log n) atTop (𝓝 (1 - 2 * γ b / d))) ∧
    -- (ii), at the boundary order, designs without large gaps
    (AssDesign D C.x → ∀ j, γ j = (d : ℝ) / 2 →
      Tendsto (fun n : ℕ => I.info n C.η0 j j / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef j * Vd d) / d)) ∧
      Tendsto (fun n : ℕ => I.infoField n 0 C.η0 j j / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef j * Vd d) / d))) ∧
    -- every term `θ_J` of the boundary order
    (∀ J, γ J = (d : ℝ) / 2 →
      -- (ii), with the other terms estimated
      ((∀ a, a ≠ J → γ a < (d : ℝ) / 2) →
        (∃ cG > 0, ∀ᶠ K in atTop, ∀ x : {i : Fin q // i ≠ J} → ℝ,
          cG * (x ⬝ᵥ x) ≤ ∫ ω in (closedAnnulus 1 K : Set E), (∑ i, x i * (s i ω / bPaper s i K)) ^ 2) →
        AssDesign D C.x →
        Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) J / Real.log n) atTop
          (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d)) ∧
        Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) J / Real.log n) atTop
          (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ d) * (Acoef J * Vd d) / d))) ∧
      -- (iii), under the uniformity clause on the curve `θ₀ + xe_J`
      (∀ (Fd S2 : ℕ → ℝ → E → ℝ) (δ₀ : ℝ), 0 < δ₀ →
        (∀ n x, |x| ≤ δ₀ → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single J 1) C.η0 ω) (Fd n x ω) x) →
        AssUnifCurve C J Fd S2 δ₀ →
        -- on the submodel `θ₀ + xe_J`
        (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
          c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
          ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
            ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
              ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
                ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
                  (C.Sig n (x • Pi.single J 1) C.η0))) ∧
        -- on the full model
        (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
          c < 1 / ((volume (closure D)).toReal * Acoef J * Vd d / (2 * d * (2 * Real.pi) ^ d)) →
          ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
            ∃ u : Fin q → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
              ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
                ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u J)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
                  (C.Sig n u C.η0))))) := by
  intro I
  have h0 : ‖(0 : Fin q → ℝ)‖ < δU := by rw [norm_zero]; exact hδU
  have hDrE : ∀ n ω, HasFDerivAt (fun u => C.F n u C.η0 ω / C.f0 ω - 1) (DrE n 0 C.η0 ω) 0 :=
    fun n ω => hC1 n 0 h0 ω
  have hDs0 : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n b ω =>
    fderiv_single_eq_of_log C hpos (hDrE n ω) (hsD n b ω)
  have hdr0 : ∀ n a, Measurable fun ω => DrE n 0 C.η0 ω (Pi.single a 1) := fun n a => by
    have e : (fun ω => DrE n 0 C.η0 ω (Pi.single a 1)) = s a := funext (hDs0 n a)
    rw [e]; exact (hS.diff a).continuous.measurable
  have hdom := dom_of_logScore C hpos DrE hC1 hscb
  have hderiv : ∀ n a, HasDerivAt (fun t : ℝ => I.Sig n (t • Pi.single a 1) C.η0) (I.dSig n C.η0 a) 0 :=
    fun n a => hasDerivAt_Sig_loc C DrE hδU hC1 (hdr0 n a) (C.f0_int.const_mul (Cs * Real.exp (Cs * δU)))
      (fun ω t ht => hdom n a ω t ht)
  have hfield : ∀ n, I.infoField n 0 C.η0 = I.info n C.η0 := fun n =>
    infoField_zero_loc C hx hpos DrE n (hderiv n)
  refine ⟨hderiv, hfield, ?_⟩
  simp only [hfield, and_self]
  -- the information clauses for `½tr(Σ⁻¹Σ'Σ⁻¹Σ')`
  have hseven : ∀ b ω, s b (-ω) = s b ω := score_even_of_even C hsD hFeven
  obtain ⟨DrE', hinfo, hDsη, hdrm, hdri⟩ := paper_frozen C hS hx hpos hsD hDrE
  have hDs' : ∀ n b ω, DrE' n 0 C.η0 ω (Pi.single b 1) = s b ω := fun n => hDsη n C.η0
  refine ⟨fun n => ?_, fun b hb => ?_, fun j hj ε hε => ?_, fun hdes b hb => ?_, fun hdes j hj => ?_,
    fun J hγJ => ⟨fun hlow hgram hdes => ?_, fun Fd S2 δ₀ hδ₀ hFd hU => ?_⟩⟩
  · have h := designs_i_concrete C hx hpos hdri τ (fun n ω => (hDs' n τ ω).trans (hτ ω)) n
    rw [hinfo n, hKn n] at h
    exact h
  · obtain ⟨Cu, h⟩ := designs_upper_any hd C hE hS hx hpos hdri hDs' hD hvol hKn hxD b hb
    exact ⟨Cu, fun n hn => by rw [← hinfo n]; exact h n hn⟩
  · have h := (designs_boundary_any hd C hE hS hseven hx hpos hdrm hdri hDs' hD hfr hvol hKn hxD j hj).1 ε hε
    exact h.mono fun n hn => by rw [← hinfo n]; exact hn
  · exact designs_ii_intermediate_paper hd C hE hS hx hpos hFeven hsD hDrE hD hfr hvol hKn hxD hdes b hb
  · have h := (designs_boundary_any hd C hE hS hseven hx hpos hdrm hdri hDs' hD hfr hvol hKn hxD j hj).2 hdes
    exact h.congr fun n => congrArg (fun M => M j j / Real.log n) (hinfo n)
  · have hB := boundaryScoreAss_of_paper hd J hS hγJ hlow hgram
    obtain ⟨Cg, hCg⟩ := hS.logGrad
    have hDen := boundaryDensityAss_of_paper hE hS.f_diff hCg
    have h := (designs_ii_boundary_concrete hd J hB (hS.A_pos J) hseven C hDen hE.even hx hpos hdrm hdri hDs' hD
      hfr hvol hKn hxD hdes).2
    exact h.congr fun n => congrArg (fun M => GaussianLean.Skeleton.P2effInfo M J / Real.log n) (hinfo n)
  · obtain ⟨-, -, -, -, -, -, hsub, hfull⟩ := designs_paper_F4 hd J C hE hS hγJ hx hpos hFeven hsD hDrE hD hfr
      hvol hKn hxD τ hτ hδ₀ hFd hU
    exact ⟨hsub, hfull⟩

/-! ## Witnesses -/

local notation "E4" => EuclideanSpace ℝ (Fin 4)

set_option maxHeartbeats 2000000 in
/-- **`designs_paper_F5` on the Matérn witness in `d = 4`** (cube design, `θ_0 = α²` at the boundary order,
`τ = 1`; `ass:score`(a) on the neighbourhood with `δ_U = 1`, `C_s = max(1, β/α)`): `Iₙ(0,η₀) = ½tr(Σ⁻¹Σ'Σ⁻¹Σ')`;
for both: (i) `(I_n)_{11} = n/2`; (ii) `(I_n)_{00} ≤ (β²/(64π²) + ε) log n` eventually; `log (I_n)_{11}/log n → 1`;
`(I_n)_{00}/log n → β²/(64π²)`; `I^eff/log n → β²/(64π²)`; (iii) for the full model, every `c < 64π²/β²`. -/
theorem designs_matern_F5 {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    let C := maternP1 hα hβ id (cubePt 4)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFam_pos hα β u ω)
      (maternDrE α β)
    (∀ n, I.infoField n 0 C.η0 = I.info n C.η0) ∧
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2 ∧ I.infoField n 0 C.η0 1 1 = (n : ℝ) / 2) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, I.info n C.η0 0 0 ≤ (β ^ 2 / (64 * Real.pi ^ 2) + ε) * Real.log n ∧
      I.infoField n 0 C.η0 0 0 ≤ (β ^ 2 / (64 * Real.pi ^ 2) + ε) * Real.log n) ∧
    (Tendsto (fun n : ℕ => Real.log (I.info n C.η0 1 1) / Real.log n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => Real.log (I.infoField n 0 C.η0 1 1) / Real.log n) atTop (𝓝 1)) ∧
    (Tendsto (fun n : ℕ => I.info n C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
      Tendsto (fun n : ℕ => I.infoField n 0 C.η0 0 0 / Real.log n) atTop (𝓝 (β ^ 2 / (64 * Real.pi ^ 2)))) ∧
    (Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.info n C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2))) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo (I.infoField n 0 C.η0) 0 / Real.log n) atTop
      (𝓝 (β ^ 2 / (64 * Real.pi ^ 2)))) ∧
    (∀ (θhat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → ℝ), (∀ n, Measurable (θhat n)) → ∀ θ0 : ℝ, ∀ c : ℝ,
      c < 64 * Real.pi ^ 2 / β ^ 2 →
      ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ u : Fin 2 → ℝ, ‖u‖ ≤ M / √(Real.log n) ∧
          ENNReal.ofReal c < ENNReal.ofReal (Real.log n) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - (θ0 + u 0)) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              (C.Sig n u C.η0))) := by
  intro C I
  have hβ0 : 0 < β := by linarith
  have hx : ∀ n, Function.Injective (C.x n) := fun n => cubePt_injective (by norm_num) n
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ u _ ω => maternFam_pos hα β u ω
  have hC1 : ∀ n (u : Fin 2 → ℝ), ‖u‖ < 1 → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (maternDrE α β n u C.η0 ω) u :=
    fun n u _ ω => (maternG_diff hα β ω u).hasFDerivAt
  have hscb : ∀ n a (t : ℝ), |t| < 1 → ∀ ω,
      |maternDrE α β n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤
        max 1 (β / α) * C.F n (t • Pi.single a 1) C.η0 ω :=
    fun n a t _ ω => maternDrED_logScore (d := 4) hα hβ0.le a t ω
  have hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω))
      (maternScore α β b ω) (0 : ℝ) := fun n b ω => by
    rw [← maternDrE_zero hα β n C.η0 b ω]
    exact log_hasDerivAt_of_fderiv C hpos (hC1 n 0 (by rw [norm_zero]; exact one_pos) ω)
  have hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω := fun n u ω => by
    show maternFam α β u (-ω) = maternFam α β u ω
    simp only [maternFam, maternDens_even]
  have hFd : ∀ n x, |x| ≤ 1 → ∀ ω, HasDerivAt (fun t => C.F n (t • Pi.single 0 1) C.η0 ω) (maternFd α β x ω) x :=
    fun n x _ ω => (maternFd_hasDerivAt hα β ω x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => maternCurve hα hβ n t ω)
  have hgram := (maternBoundaryScore hα hβ0).gram
  have hlow : ∀ a : Fin 2, a ≠ 0 → (![2, 0] : Fin 2 → ℝ) a < ((4 : ℕ) : ℝ) / 2 := fun a => by
    fin_cases a <;> intro hne <;> first | exact absurd rfl hne | norm_num
  have hD := designs_paper_F5 (d := 4) (by norm_num) C (maternAssEllip hα hβ) (maternAssScoreRegjet hα hβ0)
    hx hpos hFeven hsD one_pos hC1 hscb unitCube_bounded (unitCube_convex.addHaar_frontier volume)
    (by rw [unitCube_volume]; norm_num) (fun n => rfl) (fun n j => cubePt_mem j) 1 (maternScore_one α β)
  have hfield : ∀ n, I.infoField n 0 C.η0 = I.info n C.η0 := hD.2.1
  obtain ⟨-, -, hi, -, hbup, hint, hbd, hJ⟩ := hD
  have hγ0 : (![2, 0] : Fin 2 → ℝ) 0 = ((4 : ℕ) : ℝ) / 2 := by norm_num
  obtain ⟨heff, hiii⟩ := hJ 0 hγ0
  obtain ⟨-, hfull⟩ := hiii _ _ 1 one_pos hFd (maternAssUnifCurve hα hβ)
  have hdes := assDesign_cube (d := 4) (by norm_num)
  have hA0 : (![β ^ 2, 1] : Fin 2 → ℝ) 0 = β ^ 2 := rfl
  have hκ : (volume (closure (unitCube 4))).toReal / (2 * (2 * Real.pi) ^ 4) * ((![β ^ 2, 1] : Fin 2 → ℝ) 0 *
      Vd 4) / ((4 : ℕ) : ℝ) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκu : (volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4) = β ^ 2 / (64 * Real.pi ^ 2) := by
    rw [hA0, unitCube_volume, Vd_four]; push_cast; field_simp; ring
  have hκ' : 1 / ((volume (closure (unitCube 4))).toReal * (![β ^ 2, 1] : Fin 2 → ℝ) 0 * Vd 4 /
      (2 * ((4 : ℕ) : ℝ) * (2 * Real.pi) ^ 4)) = 64 * Real.pi ^ 2 / β ^ 2 := by
    rw [hκu]; field_simp
  refine ⟨hfield, ?_⟩
  simp only [hfield, and_self]
  have hup := hbup 0 hγ0
  rw [hκu] at hup
  have hb1 := (hbd hdes 0 hγ0).1
  rw [hκ] at hb1
  have hb2 := (heff hlow hgram hdes).1
  rw [hκ] at hb2
  have h1 := (hint hdes 1 (by norm_num)).1
  have hg1 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 1 / ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [hg1] at h1
  exact ⟨fun n => (hi n).1, fun ε hε => (hup ε hε).mono fun n h => h.1, h1, hb1, hb2,
    fun θhat hT θ0 c hc => hfull θhat hT θ0 c (by rw [hκ']; exact hc)⟩

lemma six_half_lt {β : ℝ} (hβ : 3 < β) : ((6 : ℕ) : ℝ) / 2 < β := by norm_num; linarith

set_option maxHeartbeats 2000000 in
/-- **`designs_paper_F5` on the Matérn witness in `d = 6`** (cube design, `β > 3`, `τ = 1`): the range coordinate
`θ_0` has intermediate order `γ_0 = 2`, `0 < 2 < 3 = d/2`, so the clauses `n^{1-2γ/d} = n^{1/3}` are exercised.
For `½tr(Σ⁻¹Σ'Σ⁻¹Σ')` and for the Fisher information field (equal): (i) `(I_n)_{11} = n/2`; (ii), any design:
`(I_n)_{00} ≤ C_u n^{1/3}`; (ii), on the cube design: `log (I_n)_{00}/log n → 1/3`, `log (I_n)_{11}/log n → 1`. -/
theorem designs_matern_F5_six {α β : ℝ} (hα : 0 < α) (hβ : 3 < β) :
    let C := maternP1D (d := 6) hα (six_half_lt hβ) id (cubePt 6)
    let I := C.toCovData (fun n => cubePt_injective (by norm_num) n) (fun _ u _ ω => maternFamD_pos hα β u ω)
      (maternDrED 6 α β)
    (∀ n, I.infoField n 0 C.η0 = I.info n C.η0) ∧
    (∀ n, I.info n C.η0 1 1 = (n : ℝ) / 2 ∧ I.infoField n 0 C.η0 1 1 = (n : ℝ) / 2) ∧
    (∃ Cu : ℝ, ∀ n : ℕ, 1 ≤ n → I.info n C.η0 0 0 ≤ Cu * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      I.infoField n 0 C.η0 0 0 ≤ Cu * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
    (Tendsto (fun n : ℕ => Real.log (I.info n C.η0 0 0) / Real.log n) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun n : ℕ => Real.log (I.infoField n 0 C.η0 0 0) / Real.log n) atTop (𝓝 (1 / 3))) ∧
    (Tendsto (fun n : ℕ => Real.log (I.info n C.η0 1 1) / Real.log n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => Real.log (I.infoField n 0 C.η0 1 1) / Real.log n) atTop (𝓝 1)) := by
  intro C I
  have hβ0 : 0 < β := by linarith
  have hx : ∀ n, Function.Injective (C.x n) := fun n => cubePt_injective (by norm_num) n
  have hpos : ∀ n u η ω, 0 < C.F n u η ω := fun _ u _ ω => maternFamD_pos hα β u ω
  have hC1 : ∀ n (u : Fin 2 → ℝ), ‖u‖ < 1 → ∀ ω,
      HasFDerivAt (fun v => C.F n v C.η0 ω / C.f0 ω - 1) (maternDrED 6 α β n u C.η0 ω) u :=
    fun n u _ ω => (maternGD_diff hα β ω u).hasFDerivAt
  have hscb : ∀ n a (t : ℝ), |t| < 1 → ∀ ω,
      |maternDrED 6 α β n (t • Pi.single a 1) C.η0 ω (Pi.single a 1)| * C.f0 ω ≤
        max 1 (β / α) * C.F n (t • Pi.single a 1) C.η0 ω :=
    fun n a t _ ω => maternDrED_logScore hα hβ0.le a t ω
  have hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C.F n (t • Pi.single b 1) C.η0 ω))
      (maternScoreD 6 α β b ω) (0 : ℝ) := fun n b ω => by
    rw [← maternDrED_zero hα β n C.η0 b ω]
    exact log_hasDerivAt_of_fderiv C hpos (hC1 n 0 (by rw [norm_zero]; exact one_pos) ω)
  have hFeven : ∀ n u ω, C.F n u C.η0 (-ω) = C.F n u C.η0 ω := fun n u ω => by
    show maternFamD 6 α β u (-ω) = maternFamD 6 α β u ω
    simp only [maternFamD, maternDens_even]
  have hD := designs_paper_F5 (d := 6) (by norm_num) C (maternAssEllipD hα (six_half_lt hβ))
    (maternAssScoreRegjetD hα hβ0) hx hpos hFeven hsD one_pos hC1 hscb unitCube_bounded
    (unitCube_convex.addHaar_frontier volume) (by rw [unitCube_volume]; norm_num) (fun n => rfl)
    (fun n j => cubePt_mem j) 1 (maternScoreD_one α β)
  have hfield : ∀ n, I.infoField n 0 C.η0 = I.info n C.η0 := hD.2.1
  obtain ⟨-, -, hi, hup, -, hint, -, -⟩ := hD
  have hdes := assDesign_cube (d := 6) (by norm_num)
  have hγ0 : (![2, 0] : Fin 2 → ℝ) 0 < ((6 : ℕ) : ℝ) / 2 := by norm_num
  have hγ1 : (![2, 0] : Fin 2 → ℝ) 1 < ((6 : ℕ) : ℝ) / 2 := by norm_num
  have he0 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 0 / ((6 : ℕ) : ℝ) = 1 / 3 := by norm_num
  have he1 : (1 : ℝ) - 2 * (![2, 0] : Fin 2 → ℝ) 1 / ((6 : ℕ) : ℝ) = 1 := by norm_num
  refine ⟨hfield, ?_⟩
  simp only [hfield, and_self]
  obtain ⟨Cu, hCu⟩ := hup 0 hγ0
  have h0 := (hint hdes 0 hγ0).1
  have h1 := (hint hdes 1 hγ1).1
  rw [he0] at hCu h0
  rw [he1] at h1
  exact ⟨fun n => (hi n).1, ⟨Cu, fun n hn => (hCu n hn).1⟩, h0, h1⟩

end MLEJets.Part1Lower
